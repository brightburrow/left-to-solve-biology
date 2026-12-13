#!/usr/bin/env python3
"""
Standalone exact certified upper bound on the 4-letter DNA Chvatal-Sankoff
constant gamma_4 (lefttosolve.com / chvatal-sankoff-dna-alphabet).

Mathematical architecture (100% original, self-contained):
  1. Asymmetric canonical backtracking automaton UP > DIAG > LEFT (UD) with
     exact bit-parallel LCS differential DP (4 bitwise ops per transition),
     leading-1 zero-loss stripping, and depth-0 forbidden-letter tracking.
  2. 3-letter pattern Jensen tilting (5 canonical equality patterns on {0,1,2,3}^3
     with exact frequencies F = (1, 3, 3, 3, 6) summing to 16) + exact rational
     step weights (c_X, c_Y), yielding an exact Python-int power inequality with
     ZERO floating-point trust.
  3. Monotone Covering Lemma for ALL coarsening operations:
       - drop_front(u), drop_front(v), and 2-step drop_front combinations
         (df_u+df_v, df_u^2, df_v^2)
       - del_int_0(u/v, s): delete any interior 0-bit (A[s] == 0 or B[s] == 0)
       - 1- or 2-step prefix `coarsen_one` followed by any of the above
       - base0_relax: clear (vf, uf) -> (0, 0) at lx = ly = 0 (strictly weaker
         forbidden set 0 <= vf, 0 <= uf -> guaranteed finite closure).
  4. Top-3 Cached Howard Policy Iteration on the coarsening map: for every
     out-of-set transition s', we record the 3 lowest-v valid coarsening
     destinations (and 1-byte coarsening witness tags `op_tag[e]`), enabling
     multiple instant Howard policy updates per graph build with zero extra
     hash lookups.
  5. Independent zero-float-trust witnessed exact int64 certification:
     re-computes every transition from scratch via `step_batch_raw`, verifies
     the monotone preconditions of `op_tag[e]`, applies that single proved
     coarsening operation, looks up the exact canonical destination in S, and
     verifies sum_e W_e V[dst_e] <= D V[i] in exact int64 (0 violations, proven
     overflow margin) plus exact Python-int Jensen and tail inequalities.
"""

import gc
import json
import sys
import time
import numpy as np

# ---------------------------------------------------------------------------
# 1. Exact rational parameters & target claim
# ---------------------------------------------------------------------------
P_NUM = 33
Q_DEN = 49     # 0.6734694 (strictly below Kirschenman 2026 0.678861544257)

DC = 1000
CX = (189, 168, 169, 168, 160, 167)
CY = (189, 168, 169, 168, 160, 166)
PAT_FREQ = (1, 3, 3, 3, 6)
YD = 5000

SEED_CAP_N = 1_600_000
ROUND_SCHEDULE = (
    # (target_N, max_int0_pos, pre_frac, exp_frac)
    (2_800_000, 5, 0.45, 0.50),
    (3_800_000, 5, 0.45, 0.50),
    (3_800_000, 5, 0.35, 0.40),
)
RD0_INT0_POS = 5
SE_INT0_POS = 5
MAX_CSTEP = 2
PROTECT_L = 5
MAX_SIDE = 11
MAX_L = 12
CHUNK = 160_000
BFS_CHUNK = 220_000
LA_CHUNK = 110_000
DST_MASK = np.uint32(0x00FFFFFF)

C_BITS = 23
C_M = 1 << C_BITS
C_MASK = np.uint64(C_M - 1)
EMPTY_KEY = np.uint64(0xFFFFFFFFFFFFFFFF)
NOT_FOUND = np.uint32(0xFFFFFFFF)
HASH_MUL = np.uint64(0xBF58476D1CE4E5B9)

# Witness op_tag constants (uint8)
# Tags   0..41:  0 prefix coarsen_one steps + 1-step op
# Tags 100..141: 1 prefix coarsen_one step  + 1-step op (100 = exact after 1 coarsen_one)
# Tags 200..241: 2 prefix coarsen_one steps + 1-step op (200 = exact after 2 coarsen_one)
# Tag  255:      deterministic coarsen_one chain (+ base0_relax at lx=ly=0)
TAG_EXACT   = 0
TAG_DF_U    = 1
TAG_DF_V    = 2
TAG_DF_UV   = 3
TAG_DF_U2   = 4
TAG_DF_V2   = 5
TAG_INT0_U  = 10   # + pos (1..11)
TAG_INT0_V  = 30   # + pos (1..11)
TAG_CHAIN   = 255


# ---------------------------------------------------------------------------
# 2. Precomputed Lookup Tables
# ---------------------------------------------------------------------------
def _build_luts():
    lxly_pack = np.full((15, 15), 255, dtype=np.uint8)
    lxly_lx = np.zeros(128, dtype=np.uint8)
    lxly_ly = np.zeros(128, dtype=np.uint8)
    code = 0
    for lx in range(13):
        for ly in range(13 - lx):
            lxly_pack[lx, ly] = code
            lxly_lx[code] = lx
            lxly_ly[code] = ly
            code += 1

    pat_map = {}
    pat_lut = np.full((25, 4), 5, dtype=np.uint8)
    nxt_p = 0
    for h1 in range(4):
        for h2 in range(4):
            for c in range(4):
                rm = {}
                seq = []
                for ch in (h1, h2, c):
                    if ch not in rm:
                        rm[ch] = len(rm)
                    seq.append(rm[ch])
                t = tuple(seq)
                if t not in pat_map:
                    pat_map[t] = nxt_p
                    nxt_p += 1
                pat_lut[h1 * 5 + h2, c] = pat_map[t]
    assert nxt_p == 5

    h_next = np.empty((25, 4), dtype=np.uint8)
    h_last = np.empty(25, dtype=np.uint8)
    cs_h = np.zeros(25, dtype=np.uint8)
    for h in range(25):
        h1, h2 = h // 5, h % 5
        h_last[h] = h2
        if h1 < 4: cs_h[h] |= (1 << h1)
        if h2 < 4: cs_h[h] |= (1 << h2)
        for c in range(4):
            h_next[h, c] = h2 * 5 + c

    trail1 = np.zeros(4096, dtype=np.uint8)
    last1_p1 = np.zeros(4096, dtype=np.uint8)
    pop12 = np.zeros(4096, dtype=np.uint8)
    for m in range(4096):
        p = 0
        x = m
        while x & 1:
            p += 1
            x >>= 1
        trail1[m] = p
        last1_p1[m] = m.bit_length()
        pop12[m] = m.bit_count()

    pack2 = np.zeros(256, dtype=np.uint8)
    for b in range(256):
        v = 0
        for k in range(4):
            if (b >> (2 * k)) & 1:
                v |= (1 << k)
        pack2[b] = v

    charset6 = np.zeros((7, 4096), dtype=np.uint8)
    f6_d = [np.full((7, 4096), 64, dtype=np.uint8) for _ in range(4)]
    for L in range(1, 7):
        for chunk in range(4096):
            cs = 0
            fp = [64, 64, 64, 64]
            for pos in range(L):
                ch = (chunk >> (2 * pos)) & 3
                cs |= (1 << ch)
                if fp[ch] == 64:
                    fp[ch] = pos
            charset6[L, chunk] = cs
            for d in range(4):
                f6_d[d][L, chunk] = fp[d]

    fh_d = [np.full(25, 64, dtype=np.uint8) for _ in range(4)]
    for h in range(25):
        h1, h2 = h // 5, h % 5
        if h1 < 4:
            fh_d[h1][h] = 0
        if h2 < 4 and fh_d[h2][h] == 64:
            fh_d[h2][h] = 1

    abs_d = [np.empty(256, dtype=np.uint8) for _ in range(4)]
    for d in range(4):
        for vf in range(16):
            for uf in range(16):
                fk = (((vf >> d) & 1) << 1) | ((uf >> d) & 1)
                abs_d[d][(vf << 4) | uf] = 128 + (fk << 2) + d

    perms = []
    def _gen(cur):
        if len(cur) == 4:
            perms.append(tuple(cur))
            return
        for d in range(4):
            if d not in cur:
                _gen(cur + [d])
    _gen([])
    assert perms[0] == (0, 1, 2, 3)
    rank_to_pidx = np.zeros(256, dtype=np.uint8)
    for idx, p in enumerate(perms):
        rank_to_pidx[(p[0] << 6) | (p[1] << 4) | (p[2] << 2) | p[3]] = idx

    remap6 = np.empty((24, 4096), dtype=np.uint16)
    remap_h = np.empty((24, 25), dtype=np.uint8)
    remap_forb = np.empty((24, 16), dtype=np.uint8)
    for idx, p in enumerate(perms):
        p5 = p + (4,)
        for chunk in range(4096):
            out = 0
            for pos in range(6):
                ch = (chunk >> (2 * pos)) & 3
                out |= (p[ch] << (2 * pos))
            remap6[idx, chunk] = out
        for h in range(25):
            remap_h[idx, h] = p5[h // 5] * 5 + p5[h % 5]
        for fb in range(16):
            nf = 0
            for d in range(4):
                if (fb >> d) & 1:
                    nf |= (1 << p[d])
            remap_forb[idx, fb] = nf

    return (
        lxly_pack, lxly_lx, lxly_ly, pat_lut, h_next, h_last, cs_h,
        trail1, last1_p1, pop12, pack2, charset6,
        f6_d[0], f6_d[1], f6_d[2], f6_d[3],
        fh_d[0], fh_d[1], fh_d[2], fh_d[3],
        abs_d[0], abs_d[1], abs_d[2], abs_d[3],
        rank_to_pidx, remap6, remap_h, remap_forb, perms
    )


(
    LXLY_PACK, LXLY_LX, LXLY_LY, PAT_LUT, H_NEXT, H_LAST, CS_H,
    TRAIL1, LAST1_P1, POP12, PACK2, CHARSET6,
    F6_0, F6_1, F6_2, F6_3,
    FH_0, FH_1, FH_2, FH_3,
    ABS_0, ABS_1, ABS_2, ABS_3,
    RANK_TO_PIDX, REMAP6, REMAP_H, REMAP_FORB, S4_PERMS
) = _build_luts()


def _shift_lut(arr, off):
    return np.where(arr < 64, arr + np.uint8(off), np.uint8(64))


F6_UHI = tuple(_shift_lut(t, 6) for t in (F6_0, F6_1, F6_2, F6_3))
F6_VLO = tuple(_shift_lut(t, 14) for t in (F6_0, F6_1, F6_2, F6_3))
F6_VHI = tuple(_shift_lut(t, 20) for t in (F6_0, F6_1, F6_2, F6_3))
FH_HX  = tuple(_shift_lut(t, 12) for t in (FH_0, FH_1, FH_2, FH_3))
FH_HY  = tuple(_shift_lut(t, 26) for t in (FH_0, FH_1, FH_2, FH_3))
F6_ULO = (F6_0, F6_1, F6_2, F6_3)
ABS_D  = (ABS_0, ABS_1, ABS_2, ABS_3)


# ---------------------------------------------------------------------------
# 3. Vectorized LCS DP, Coarsening Primitives, Pack/Unpack, S_4 Canon
# ---------------------------------------------------------------------------
def implied_forb_vec(mask, ch, ln):
    lp = LAST1_P1[mask].astype(np.int32)
    tl = ln.astype(np.int32) - lp
    ut = ch >> (lp << 1).astype(np.uint32)
    l1 = np.minimum(tl, 6)
    l2 = np.maximum(tl - 6, 0)
    return CHARSET6[l1, ut & np.uint32(0xFFF)] | CHARSET6[l2, (ut >> np.uint32(12)) & np.uint32(0xFFF)]


def dp_step_vec(mask, ch, ln, c):
    rep = np.uint32(c) * np.uint32(0x555555)
    x = ch ^ rep
    eq_even = (~(x | (x >> np.uint32(1)))) & np.uint32(0x555555)
    M = (
        PACK2[eq_even & np.uint32(0xFF)].astype(np.uint32)
        | (PACK2[(eq_even >> np.uint32(8)) & np.uint32(0xFF)].astype(np.uint32) << np.uint32(4))
        | (PACK2[(eq_even >> np.uint32(16)) & np.uint32(0xFF)].astype(np.uint32) << np.uint32(8))
    )
    full = (np.uint32(1) << ln.astype(np.uint32)) - np.uint32(1)
    M &= full
    m32 = mask.astype(np.uint32)
    V = full ^ m32
    S = V + (V & M)
    inc = ((S >> ln.astype(np.uint32)) & np.uint32(1)).astype(np.uint8)
    nm = ((m32 | M) & (~S) & full).astype(np.uint16)
    r1_neg = (ln == 0) | (((nm >> np.maximum(ln.astype(np.int32) - 1, 0).astype(np.uint16)) & np.uint16(1)) != 0)
    return nm, inc, r1_neg


def strip_lead1_vec(ch, mask, ln):
    p = TRAIL1[mask].astype(np.uint32)
    p = np.minimum(p, ln.astype(np.uint32))
    ch2 = ch >> (p << np.uint32(1))
    m2 = (mask >> p.astype(np.uint16)).astype(np.uint16)
    l2 = (ln - p.astype(np.uint8)).astype(np.uint8)
    return ch2, m2, l2


def drop_front_vec(ch, mask, ln):
    nz = ln > 0
    ch2 = np.where(nz, ch >> np.uint32(2), ch)
    m2 = np.where(nz, mask >> np.uint16(1), mask).astype(np.uint16)
    l2 = np.where(nz, ln - np.uint8(1), ln).astype(np.uint8)
    return strip_lead1_vec(ch2, m2, l2)


def del_pos_vec(ch, mask, ln, pos):
    u_lo = ch & np.uint32((1 << (2 * pos)) - 1)
    u_hi = (ch >> np.uint32(2 * (pos + 1))) << np.uint32(2 * pos)
    ch2 = u_lo | u_hi
    m_lo = mask & np.uint16((1 << pos) - 1)
    m_hi = (mask >> np.uint16(pos + 1)) << np.uint16(pos)
    m2 = (m_lo | m_hi).astype(np.uint16)
    l2 = (ln - np.uint8(1)).astype(np.uint8)
    return strip_lead1_vec(ch2, m2, l2)


def _pack_direct_hi(u, A, lx, v, B, ly, fixed_hi):
    lx64 = lx.astype(np.uint64)
    uv = u.astype(np.uint64) | (v.astype(np.uint64) << (lx64 << np.uint64(1)))
    AB = A.astype(np.uint64) | (B.astype(np.uint64) << lx64)
    return uv | (AB << np.uint64(24)) | (LXLY_PACK[lx, ly].astype(np.uint64) << np.uint64(46)) | fixed_hi


def _remap_str_sparse(pn, ch, ln):
    res = REMAP6[pn, ch & np.uint32(0xFFF)].astype(np.uint32)
    hi = np.flatnonzero(ln > 6)
    if len(hi) > 0:
        res[hi] |= (REMAP6[pn[hi], (ch[hi] >> np.uint32(12)) & np.uint32(0xFFF)].astype(np.uint32) << np.uint32(12))
    mask = (np.uint32(1) << (ln.astype(np.uint32) << np.uint32(1))) - np.uint32(1)
    return res & mask


def _finish_pack_with_pidx(pidx, u, A, lx, hx, v, B, ly, hy, in_down, vf, uf):
    nz = np.flatnonzero(pidx != 0)
    if len(nz) == 0:
        u2, v2, hx2, hy2, vf2, uf2 = u, v, hx, hy, vf, uf
    elif len(nz) == len(pidx):
        u2 = _remap_str_sparse(pidx, u, lx)
        v2 = _remap_str_sparse(pidx, v, ly)
        hx2 = REMAP_H[pidx, hx]; hy2 = REMAP_H[pidx, hy]
        vf2 = REMAP_FORB[pidx, vf]; uf2 = REMAP_FORB[pidx, uf]
    else:
        u2 = u.copy(); v2 = v.copy()
        hx2 = hx.copy(); hy2 = hy.copy(); vf2 = vf.copy(); uf2 = uf.copy()
        pn = pidx[nz]
        u2[nz] = _remap_str_sparse(pn, u[nz], lx[nz])
        v2[nz] = _remap_str_sparse(pn, v[nz], ly[nz])
        hx2[nz] = REMAP_H[pn, hx[nz]]; hy2[nz] = REMAP_H[pn, hy[nz]]
        vf2[nz] = REMAP_FORB[pn, vf[nz]]; uf2[nz] = REMAP_FORB[pn, uf[nz]]

    lx64 = lx.astype(np.uint64)
    uv = u2.astype(np.uint64) | (v2.astype(np.uint64) << (lx64 << np.uint64(1)))
    AB = A.astype(np.uint64) | (B.astype(np.uint64) << lx64)
    lxly = LXLY_PACK[lx, ly].astype(np.uint64)
    return (
        uv
        | (AB << np.uint64(24))
        | (hx2.astype(np.uint64) << np.uint64(36))
        | (hy2.astype(np.uint64) << np.uint64(41))
        | (lxly << np.uint64(46))
        | (in_down.astype(np.uint64) << np.uint64(53))
        | (vf2.astype(np.uint64) << np.uint64(54))
        | (uf2.astype(np.uint64) << np.uint64(58))
    )


def _ranks_to_pidx(k0, k1, k2, k3):
    r0 = (k1 < k0).astype(np.uint8) + (k2 < k0).astype(np.uint8) + (k3 < k0).astype(np.uint8)
    r1 = (k0 < k1).astype(np.uint8) + (k2 < k1).astype(np.uint8) + (k3 < k1).astype(np.uint8)
    r2 = (k0 < k2).astype(np.uint8) + (k1 < k2).astype(np.uint8) + (k3 < k2).astype(np.uint8)
    r3 = np.uint8(6) - r0 - r1 - r2
    return RANK_TO_PIDX[(r0 << np.uint8(6)) | (r1 << np.uint8(4)) | (r2 << np.uint8(2)) | r3]


def pack_canon_vec(u, A, lx, hx, v, B, ly, hy, in_down, vf, uf):
    n = len(lx)
    if n == 0:
        return np.empty(0, dtype=np.uint64)
    lx_i = lx.astype(np.int32)
    ly_i = ly.astype(np.int32)
    u_lo = u & np.uint32(0xFFF)
    u_hi = (u >> np.uint32(12)) & np.uint32(0xFFF)
    v_lo = v & np.uint32(0xFFF)
    v_hi = (v >> np.uint32(12)) & np.uint32(0xFFF)
    lu1 = np.minimum(lx_i, 6); lu2 = np.maximum(lx_i - 6, 0)
    lv1 = np.minimum(ly_i, 6); lv2 = np.maximum(ly_i - 6, 0)
    fidx = (vf.astype(np.int32) << 4) | uf.astype(np.int32)

    ks = []
    for d in range(4):
        p = np.minimum(F6_ULO[d][lu1, u_lo], F6_UHI[d][lu2, u_hi])
        np.minimum(p, FH_HX[d][hx], out=p)
        np.minimum(p, F6_VLO[d][lv1, v_lo], out=p)
        np.minimum(p, F6_VHI[d][lv2, v_hi], out=p)
        np.minimum(p, FH_HY[d][hy], out=p)
        ks.append(np.where(p < np.uint8(64), (p << np.uint8(2)) + np.uint8(d), ABS_D[d][fidx]))

    pidx = _ranks_to_pidx(ks[0], ks[1], ks[2], ks[3])
    return _finish_pack_with_pidx(pidx, u, A, lx, hx, v, B, ly, hy, in_down, vf, uf)


def pack_canon_fast_u(tu, tA, tlx, tv, tB, tly, thx, thy, tid, tvf, tuf, p_tail, abs_arr):
    n = len(tlx)
    if n == 0:
        return np.empty(0, dtype=np.uint64)
    tlx_i = tlx.astype(np.int32)
    u_lo = tu & np.uint32(0xFFF)
    lu1 = np.minimum(tlx_i, 6)
    has_hi = int(tlx_i.max()) > 6
    if has_hi:
        u_hi = (tu >> np.uint32(12)) & np.uint32(0xFFF)
        lu2 = np.maximum(tlx_i - 6, 0)
    ks = []
    for d in range(4):
        p = np.minimum(F6_ULO[d][lu1, u_lo], p_tail[d])
        if has_hi:
            np.minimum(p, F6_UHI[d][lu2, u_hi], out=p)
        ks.append(np.where(p < np.uint8(64), (p << np.uint8(2)) + np.uint8(d), abs_arr[d]))
    pidx = _ranks_to_pidx(ks[0], ks[1], ks[2], ks[3])
    return _finish_pack_with_pidx(pidx, tu, tA, tlx, thx, tv, tB, tly, thy, tid, tvf, tuf)


def pack_canon_fast_v(tu, tA, tlx, tv, tB, tly, thx, thy, tid, tvf, tuf, p_head, abs_arr):
    n = len(tly)
    if n == 0:
        return np.empty(0, dtype=np.uint64)
    tly_i = tly.astype(np.int32)
    v_lo = tv & np.uint32(0xFFF)
    lv1 = np.minimum(tly_i, 6)
    has_hi = int(tly_i.max()) > 6
    if has_hi:
        v_hi = (tv >> np.uint32(12)) & np.uint32(0xFFF)
        lv2 = np.maximum(tly_i - 6, 0)
    ks = []
    for d in range(4):
        p = np.minimum(F6_VLO[d][lv1, v_lo], p_head[d])
        if has_hi:
            np.minimum(p, F6_VHI[d][lv2, v_hi], out=p)
        ks.append(np.where(p < np.uint8(64), (p << np.uint8(2)) + np.uint8(d), abs_arr[d]))
    pidx = _ranks_to_pidx(ks[0], ks[1], ks[2], ks[3])
    return _finish_pack_with_pidx(pidx, tu, tA, tlx, thx, tv, tB, tly, thy, tid, tvf, tuf)


def unpack_keys_vec(keys):
    uv = (keys & np.uint64(0xFFFFFF)).astype(np.uint32)
    AB = ((keys >> np.uint64(24)) & np.uint64(0xFFF)).astype(np.uint16)
    hx = ((keys >> np.uint64(36)) & np.uint64(31)).astype(np.uint8)
    hy = ((keys >> np.uint64(41)) & np.uint64(31)).astype(np.uint8)
    lxly = ((keys >> np.uint64(46)) & np.uint64(127)).astype(np.uint8)
    in_down = ((keys >> np.uint64(53)) & np.uint64(1)).astype(np.uint8)
    vf = ((keys >> np.uint64(54)) & np.uint64(15)).astype(np.uint8)
    uf = ((keys >> np.uint64(58)) & np.uint64(15)).astype(np.uint8)
    lx = LXLY_LX[lxly]; ly = LXLY_LY[lxly]
    lx32 = lx.astype(np.uint32)
    u = uv & ((np.uint32(1) << (lx32 << np.uint32(1))) - np.uint32(1))
    v = uv >> (lx32 << np.uint32(1))
    lx16 = lx.astype(np.uint16)
    A = (AB & ((np.uint16(1) << lx16) - np.uint16(1))).astype(np.uint16)
    B = (AB >> lx16).astype(np.uint16)
    return u, A, lx, hx, v, B, ly, hy, in_down, vf, uf


def init_v_proxy_vec(keys):
    _, A, lx, _, _, B, ly, _, idn, vf, uf = unpack_keys_vec(keys)
    score = (
        -0.07 * (lx.astype(np.float64) + ly.astype(np.float64))
        - 0.35 * POP12[uf].astype(np.float64)
        - 0.10 * POP12[vf].astype(np.float64)
        + 0.12 * POP12[A].astype(np.float64)
        + 0.06 * POP12[B].astype(np.float64)
        - 0.05 * idn.astype(np.float64)
    )
    return np.exp(score)


# ---------------------------------------------------------------------------
# 4. Dynamic-Size Flat Open-Addressing Hash Table (unrolled probe-0)
# ---------------------------------------------------------------------------
def ht_build(keys_arr, vals_arr=None):
    n = len(keys_arr)
    bits = 14
    need = max(1, int(n * 2.15))
    while (1 << bits) < need:
        bits += 1
    M = 1 << bits
    mask = np.uint64(M - 1)
    ht_k = np.full(M, EMPTY_KEY, dtype=np.uint64)
    ht_v = np.empty(M, dtype=np.uint32)
    idx = np.arange(n, dtype=np.uint32) if vals_arr is None else vals_arr.astype(np.uint32, copy=False)
    rem_k = keys_arr
    h = ((rem_k ^ (rem_k >> np.uint64(30))) * HASH_MUL) & mask
    while len(idx) > 0:
        empty = (ht_k[h] == EMPTY_KEY)
        if np.any(empty):
            eh = h[empty]
            ht_k[eh] = rem_k[empty]
            ht_v[eh] = idx[empty]
            won = (ht_v[h] == idx) & (ht_k[h] == rem_k)
        else:
            won = np.zeros(len(idx), dtype=np.bool_)
        miss = ~won
        idx = idx[miss]; rem_k = rem_k[miss]; h = (h[miss] + np.uint64(1)) & mask
    return ht_k, ht_v


def ht_lookup(ht_k, ht_v, q):
    n = len(q)
    out = np.full(n, NOT_FOUND, dtype=np.uint32)
    if n == 0:
        return out
    mask = np.uint64(len(ht_k) - 1)
    h = ((q ^ (q >> np.uint64(30))) * HASH_MUL) & mask
    tk = ht_k[h]
    hit = (tk == q)
    if np.any(hit):
        out[hit] = ht_v[h[hit]]
    act = np.flatnonzero((~hit) & (tk != EMPTY_KEY))
    if len(act) == 0:
        return out
    qk = q[act]
    h = (h[act] + np.uint64(1)) & mask
    while len(act) > 0:
        tk = ht_k[h]
        hit = (tk == qk)
        if np.any(hit):
            out[act[hit]] = ht_v[h[hit]]
        cont = (~hit) & (tk != EMPTY_KEY)
        act = act[cont]; qk = qk[cont]; h = (h[cont] + np.uint64(1)) & mask
    return out


# ---------------------------------------------------------------------------
# 5. Vectorized UD Automaton Transition Step (all 12 (mt, c) moves)
# ---------------------------------------------------------------------------
def step_batch_raw(keys):
    u, A, lx, hx, v, B, ly, hy, in_down, vf, uf = unpack_keys_vec(keys)
    n = len(keys)
    rf = implied_forb_vec(B, v, ly)
    cf = implied_forb_vec(A, u, lx)
    veff = (vf | rf) & np.uint8(15)
    ueff = (uf | cf) & np.uint8(15)
    hx_last = H_LAST[hx]

    out_src = []
    out_ec = []
    out_st = [[] for _ in range(11)]

    def _emit(mask_ok, ec_arr, nu, nA, nlx, nhx, nv, nB, nly, nhy, nid, nvf, nuf):
        idx = np.flatnonzero(mask_ok)
        if len(idx) == 0:
            return
        nu, nA, nlx = strip_lead1_vec(nu[idx], nA[idx], nlx[idx])
        nv, nB, nly = strip_lead1_vec(nv[idx], nB[idx], nly[idx])
        nhx = nhx[idx]; nhy = nhy[idx]; nid = nid[idx]
        nvf = (nvf[idx] | implied_forb_vec(nB, nv, nly)) & np.uint8(15)
        nuf = (nuf[idx] | implied_forb_vec(nA, nu, nlx)) & np.uint8(15)
        alive = (nuf != np.uint8(15))
        if not np.all(alive):
            idx = idx[alive]
            nu = nu[alive]; nA = nA[alive]; nlx = nlx[alive]; nhx = nhx[alive]
            nv = nv[alive]; nB = nB[alive]; nly = nly[alive]; nhy = nhy[alive]
            nid = nid[alive]; nvf = nvf[alive]; nuf = nuf[alive]
        if len(idx) == 0:
            return
        ec_sel = ec_arr[idx] if isinstance(ec_arr, np.ndarray) else np.full(len(idx), ec_arr, dtype=np.uint8)
        out_src.append(idx.astype(np.int32))
        out_ec.append(ec_sel)
        vals = (nu, nA, nlx, nhx, nv, nB, nly, nhy, nid, nvf, nuf)
        for k in range(11):
            out_st[k].append(vals[k])

    ones = np.ones(n, dtype=np.uint8)
    zeros = np.zeros(n, dtype=np.uint8)

    for c in range(4):
        bit = np.uint8(1 << c)
        c32 = np.uint32(c)
        px_arr = PAT_LUT[hx, c]; py_arr = PAT_LUT[hy, c]
        nhx_all = H_NEXT[hx, c]; nhy_all = H_NEXT[hy, c]

        Bn, dx, _ = dp_step_vec(B, v, ly, c)
        An, dy, r1_neg = dp_step_vec(A, u, lx, c)

        ok0 = ((veff & bit) == 0) & (dx == 0)
        if np.any(ok0):
            nu = u | (c32 << (lx.astype(np.uint32) << np.uint32(1)))
            nlx = (lx + np.uint8(1)).astype(np.uint8)
            _emit(ok0, px_arr, nu, A, nlx, nhx_all, v, Bn, ly, hy, ones, veff, (ueff | bit) & np.uint8(15))

        ok1 = (in_down == 0) & (hx_last != np.uint8(c)) & ((ueff & bit) == 0) & (dy == 0) & r1_neg
        if np.any(ok1):
            nv = v | (c32 << (ly.astype(np.uint32) << np.uint32(1)))
            nly = (ly + np.uint8(1)).astype(np.uint8)
            _emit(ok1, (np.uint8(6) + py_arr).astype(np.uint8), u, An, lx, hx, nv, B, nly, nhy_all, zeros, (veff | bit) & np.uint8(15), ueff)

        ok2 = ((ueff & bit) == 0) & (dy == 0)
        if np.any(ok2):
            nu = u | (c32 << (lx.astype(np.uint32) << np.uint32(1)))
            nA = (An | (np.uint16(1) << lx.astype(np.uint16))).astype(np.uint16)
            nlx = (lx + np.uint8(1)).astype(np.uint8)
            nv = v | (c32 << (ly.astype(np.uint32) << np.uint32(1)))
            bv = (np.uint16(1) - dx.astype(np.uint16))
            nB = (Bn | (bv << ly.astype(np.uint16))).astype(np.uint16)
            nly = (ly + np.uint8(1)).astype(np.uint8)
            ec2 = (np.uint8(12) + px_arr * np.uint8(6) + py_arr).astype(np.uint8)
            _emit(ok2, ec2, nu, nA, nlx, nhx_all, nv, nB, nly, nhy_all, zeros, zeros, zeros)

    if not out_src:
        eu32 = np.empty(0, dtype=np.uint32); eu16 = np.empty(0, dtype=np.uint16); eu8 = np.empty(0, dtype=np.uint8)
        return np.empty(0, dtype=np.int32), eu8, (eu32, eu16, eu8, eu8, eu32, eu16, eu8, eu8, eu8, eu8, eu8)
    return np.concatenate(out_src), np.concatenate(out_ec), tuple(np.concatenate(x) for x in out_st)


def coarsen_one_vec(u, A, lx, v, B, ly):
    dx = POP12[A]; dy = POP12[B]
    drop_u = (ly == 0) | ((lx > 0) & (dx > dy))
    u2, A2, lx2 = drop_front_vec(u, A, lx)
    v2, B2, ly2 = drop_front_vec(v, B, ly)
    return (
        np.where(drop_u, u2, u),
        np.where(drop_u, A2, A).astype(np.uint16),
        np.where(drop_u, lx2, lx).astype(np.uint8),
        np.where(drop_u, v, v2),
        np.where(drop_u, B, B2).astype(np.uint16),
        np.where(drop_u, ly, ly2).astype(np.uint8),
    )


def cap_state_vec(u, A, lx, hx, v, B, ly, hy, in_down, vf, uf, K, DX, DY, HX, HY):
    while True:
        over_u = (lx > HX) | (POP12[A] > DX)
        if not np.any(over_u): break
        u2, A2, lx2 = drop_front_vec(u[over_u], A[over_u], lx[over_u])
        u[over_u] = u2; A[over_u] = A2; lx[over_u] = lx2
    while True:
        over_v = (ly > HY) | (POP12[B] > DY)
        if not np.any(over_v): break
        v2, B2, ly2 = drop_front_vec(v[over_v], B[over_v], ly[over_v])
        v[over_v] = v2; B[over_v] = B2; ly[over_v] = ly2
    while True:
        over_k = (lx.astype(np.int32) + ly.astype(np.int32)) > K
        if not np.any(over_k): break
        nu, nA, nlx, nv, nB, nly = coarsen_one_vec(u[over_k], A[over_k], lx[over_k], v[over_k], B[over_k], ly[over_k])
        u[over_k] = nu; A[over_k] = nA; lx[over_k] = nlx
        v[over_k] = nv; B[over_k] = nB; ly[over_k] = nly
    vf = (vf | implied_forb_vec(B, v, ly)) & np.uint8(15)
    uf = (uf | implied_forb_vec(A, u, lx)) & np.uint8(15)
    return (uf != np.uint8(15)), u, A, lx, hx, v, B, ly, hy, in_down, vf, uf


def all_base0_zero_keys():
    hx_g, hy_g, id_g = np.meshgrid(
        np.arange(25, dtype=np.uint8),
        np.arange(25, dtype=np.uint8),
        np.arange(2, dtype=np.uint8),
        indexing='ij'
    )
    hxf = hx_g.ravel(); hyf = hy_g.ravel(); idf = id_g.ravel()
    m = len(hxf)
    z32 = np.zeros(m, dtype=np.uint32); z16 = np.zeros(m, dtype=np.uint16); z8 = np.zeros(m, dtype=np.uint8)
    return np.unique(pack_canon_vec(z32, z16, z8, hxf, z32, z16, z8, hyf, idf, z8, z8))


# ---------------------------------------------------------------------------
# 6. Top-3 Cached Howard Coarsening Resolver (always-2df + del_int_0 + 2step)
# ---------------------------------------------------------------------------
def _resolve_1step_scan(mu, mA, mlx, mhx, mv, mB, mly, mhy, mid, mvf, muf,
                        ht_k, ht_v, v_arr, check_exact=False, top3=False, want_tags=False, is_canon=False, max_int0_pos=5):
    nm = len(mlx)
    b0_id = np.full(nm, NOT_FOUND, dtype=np.uint32)
    b0_v = np.full(nm, np.inf, dtype=np.float64)
    b0_tag = np.full(nm, TAG_CHAIN, dtype=np.uint8) if want_tags else None
    if top3:
        b1_id = np.full(nm, NOT_FOUND, dtype=np.uint32)
        b2_id = np.full(nm, NOT_FOUND, dtype=np.uint32)
        b1_v = np.full(nm, np.inf, dtype=np.float64)
        b2_v = np.full(nm, np.inf, dtype=np.float64)
        b1_tag = np.full(nm, TAG_CHAIN, dtype=np.uint8) if want_tags else None
        b2_tag = np.full(nm, TAG_CHAIN, dtype=np.uint8) if want_tags else None
    else:
        b1_id = b2_id = b1_v = b2_v = b1_tag = b2_tag = None

    if nm == 0:
        if top3:
            return (b0_id, b1_id, b2_id, b0_tag, b1_tag, b2_tag) if want_tags else (b0_id, b1_id, b2_id)
        return (b0_id, b0_tag) if want_tags else b0_id

    def _update(sub_idx, tk, tag_val):
        lk = ht_lookup(ht_k, ht_v, tk)
        fnd = (lk != NOT_FOUND)
        if not np.any(fnd):
            return
        fi = sub_idx[fnd]
        flk = lk[fnd]
        fv = v_arr[flk]
        if not top3:
            better = fv < b0_v[fi]
            if np.any(better):
                bfi = fi[better]
                b0_v[bfi] = fv[better]
                b0_id[bfi] = flk[better]
                if want_tags:
                    b0_tag[bfi] = np.uint8(tag_val)
            return

        worth = fv < b2_v[fi]
        if not np.any(worth):
            return
        if not np.all(worth):
            fi = fi[worth]; flk = flk[worth]; fv = fv[worth]

        dup = (flk == b0_id[fi]) | (flk == b1_id[fi]) | (flk == b2_id[fi])
        if np.any(dup):
            keep = ~dup
            if not np.any(keep): return
            fi = fi[keep]; flk = flk[keep]; fv = fv[keep]

        m0 = fv < b0_v[fi]
        if np.any(m0):
            i0 = fi[m0]
            b2_v[i0] = b1_v[i0]; b2_id[i0] = b1_id[i0]
            b1_v[i0] = b0_v[i0]; b1_id[i0] = b0_id[i0]
            b0_v[i0] = fv[m0];   b0_id[i0] = flk[m0]
            if want_tags:
                b2_tag[i0] = b1_tag[i0]; b1_tag[i0] = b0_tag[i0]; b0_tag[i0] = np.uint8(tag_val)
        m1 = (~m0) & (fv < b1_v[fi])
        if np.any(m1):
            i1 = fi[m1]
            b2_v[i1] = b1_v[i1]; b2_id[i1] = b1_id[i1]
            b1_v[i1] = fv[m1];   b1_id[i1] = flk[m1]
            if want_tags:
                b2_tag[i1] = b1_tag[i1]; b1_tag[i1] = np.uint8(tag_val)
        m2 = (~m0) & (~m1) & (fv < b2_v[fi])
        if np.any(m2):
            i2 = fi[m2]
            b2_v[i2] = fv[m2]; b2_id[i2] = flk[m2]
            if want_tags:
                b2_tag[i2] = np.uint8(tag_val)

    if check_exact:
        ok_e = (mlx <= MAX_SIDE) & (mly <= MAX_SIDE) & ((mlx.astype(np.int32) + mly.astype(np.int32)) <= MAX_L)
        if np.any(ok_e):
            ei = np.flatnonzero(ok_e)
            ek = pack_canon_vec(mu[ei], mA[ei], mlx[ei], mhx[ei], mv[ei], mB[ei], mly[ei], mhy[ei], mid[ei], mvf[ei], muf[ei])
            _update(ei, ek, TAG_EXACT)

    mlx_i = mlx.astype(np.int32); mly_i = mly.astype(np.int32)
    mu_lo = mu & np.uint32(0xFFF); mv_lo = mv & np.uint32(0xFFF)
    lu1 = np.minimum(mlx_i, 6); lv1 = np.minimum(mly_i, 6)
    has_uhi = int(mlx_i.max()) > 6
    has_vhi = int(mly_i.max()) > 6
    if has_uhi:
        mu_hi = (mu >> np.uint32(12)) & np.uint32(0xFFF)
        lu2 = np.maximum(mlx_i - 6, 0)
    if has_vhi:
        mv_hi = (mv >> np.uint32(12)) & np.uint32(0xFFF)
        lv2 = np.maximum(mly_i - 6, 0)
    fidx = (mvf.astype(np.int32) << 4) | muf.astype(np.int32)
    p_tail_u = []
    p_head_v = []
    abs_all = []
    for d in range(4):
        phx = FH_HX[d][mhx]; phy = FH_HY[d][mhy]
        pu = F6_ULO[d][lu1, mu_lo]
        if has_uhi:
            pu = np.minimum(pu, F6_UHI[d][lu2, mu_hi])
        pv = F6_VLO[d][lv1, mv_lo]
        if has_vhi:
            pv = np.minimum(pv, F6_VHI[d][lv2, mv_hi])
        p_hx_hy = np.minimum(phx, phy)
        p_tail_u.append(np.minimum(p_hx_hy, pv))
        p_head_v.append(np.minimum(p_hx_hy, pu))
        abs_all.append(ABS_D[d][fidx])

    if is_canon:
        fixed_hi = (
            (mhx.astype(np.uint64) << np.uint64(36))
            | (mhy.astype(np.uint64) << np.uint64(41))
            | (mid.astype(np.uint64) << np.uint64(53))
            | (mvf.astype(np.uint64) << np.uint64(54))
            | (muf.astype(np.uint64) << np.uint64(58))
        )
        cs_uhx = CHARSET6[lu1, mu_lo] | CS_H[mhx]
        if has_uhi:
            cs_uhx = cs_uhx | CHARSET6[lu2, mu_hi]
    else:
        fixed_hi = None
        cs_uhx = None

    def _try_u(sub_idx, tu, tA, tlx, tag_val, same_mask=None):
        if len(sub_idx) == 0: return
        tly = mly[sub_idx]
        ok = (tlx <= MAX_SIDE) & (tly <= MAX_SIDE) & ((tlx.astype(np.int32) + tly.astype(np.int32)) <= MAX_L)
        if not np.any(ok): return
        if not np.all(ok):
            sub_idx = sub_idx[ok]; tu = tu[ok]; tA = tA[ok]; tlx = tlx[ok]; tly = tly[ok]
            if same_mask is not None: same_mask = same_mask[ok]
        if same_mask is not None:
            tk = np.empty(len(sub_idx), dtype=np.uint64)
            si = np.flatnonzero(same_mask); di = np.flatnonzero(~same_mask)
            if len(si) > 0:
                gi = sub_idx[si]
                tk[si] = _pack_direct_hi(tu[si], tA[si], tlx[si], mv[gi], mB[gi], tly[si], fixed_hi[gi])
            if len(di) > 0:
                gi = sub_idx[di]
                tk[di] = pack_canon_fast_u(
                    tu[di], tA[di], tlx[di], mv[gi], mB[gi], tly[di],
                    mhx[gi], mhy[gi], mid[gi], mvf[gi], muf[gi],
                    (p_tail_u[0][gi], p_tail_u[1][gi], p_tail_u[2][gi], p_tail_u[3][gi]),
                    (abs_all[0][gi], abs_all[1][gi], abs_all[2][gi], abs_all[3][gi])
                )
        else:
            tk = pack_canon_fast_u(
                tu, tA, tlx, mv[sub_idx], mB[sub_idx], tly,
                mhx[sub_idx], mhy[sub_idx], mid[sub_idx], mvf[sub_idx], muf[sub_idx],
                (p_tail_u[0][sub_idx], p_tail_u[1][sub_idx], p_tail_u[2][sub_idx], p_tail_u[3][sub_idx]),
                (abs_all[0][sub_idx], abs_all[1][sub_idx], abs_all[2][sub_idx], abs_all[3][sub_idx])
            )
        _update(sub_idx, tk, tag_val)

    def _try_v(sub_idx, tv, tB, tly, tag_val, same_mask=None):
        if len(sub_idx) == 0: return
        tlx = mlx[sub_idx]
        ok = (tlx <= MAX_SIDE) & (tly <= MAX_SIDE) & ((tlx.astype(np.int32) + tly.astype(np.int32)) <= MAX_L)
        if not np.any(ok): return
        if not np.all(ok):
            sub_idx = sub_idx[ok]; tv = tv[ok]; tB = tB[ok]; tly = tly[ok]; tlx = tlx[ok]
            if same_mask is not None: same_mask = same_mask[ok]
        if same_mask is not None:
            tk = np.empty(len(sub_idx), dtype=np.uint64)
            si = np.flatnonzero(same_mask); di = np.flatnonzero(~same_mask)
            if len(si) > 0:
                gi = sub_idx[si]
                tk[si] = _pack_direct_hi(mu[gi], mA[gi], tlx[si], tv[si], tB[si], tly[si], fixed_hi[gi])
            if len(di) > 0:
                gi = sub_idx[di]
                tk[di] = pack_canon_fast_v(
                    mu[gi], mA[gi], tlx[di], tv[di], tB[di], tly[di],
                    mhx[gi], mhy[gi], mid[gi], mvf[gi], muf[gi],
                    (p_head_v[0][gi], p_head_v[1][gi], p_head_v[2][gi], p_head_v[3][gi]),
                    (abs_all[0][gi], abs_all[1][gi], abs_all[2][gi], abs_all[3][gi])
                )
        else:
            tk = pack_canon_fast_v(
                mu[sub_idx], mA[sub_idx], tlx, tv, tB, tly,
                mhx[sub_idx], mhy[sub_idx], mid[sub_idx], mvf[sub_idx], muf[sub_idx],
                (p_head_v[0][sub_idx], p_head_v[1][sub_idx], p_head_v[2][sub_idx], p_head_v[3][sub_idx]),
                (abs_all[0][sub_idx], abs_all[1][sub_idx], abs_all[2][sub_idx], abs_all[3][sub_idx])
            )
        _update(sub_idx, tk, tag_val)

    def _try_uv(sub_idx, tu, tA, tlx, tv, tB, tly, tag_val):
        if len(sub_idx) == 0: return
        ok = (tlx <= MAX_SIDE) & (tly <= MAX_SIDE) & ((tlx.astype(np.int32) + tly.astype(np.int32)) <= MAX_L)
        if not np.any(ok): return
        if not np.all(ok):
            sub_idx = sub_idx[ok]; tu = tu[ok]; tA = tA[ok]; tlx = tlx[ok]
            tv = tv[ok]; tB = tB[ok]; tly = tly[ok]
        tk = pack_canon_vec(tu, tA, tlx, mhx[sub_idx], tv, tB, tly, mhy[sub_idx], mid[sub_idx], mvf[sub_idx], muf[sub_idx])
        _update(sub_idx, tk, tag_val)

    # Full 5-op (always-2df: df_u, df_u+df_v, df_u^2, df_v, df_v^2) with fast-skip on df_u, df_v, df_v^2!
    hu = np.flatnonzero(mlx > 0)
    if len(hu) > 0:
        u1, A1, lx1 = drop_front_vec(mu[hu], mA[hu], mlx[hu])
        if is_canon:
            same_u = (mlx[hu] > 1) & ((mA[hu] & np.uint16(2)) == 0) & (((mu[hu] >> np.uint32(2)) & np.uint32(3)) == 0)
            _try_u(hu, u1, A1, lx1, TAG_DF_U, same_mask=same_u)
        else:
            _try_u(hu, u1, A1, lx1, TAG_DF_U)
        huv = np.flatnonzero(mly[hu] > 0)
        if len(huv) > 0:
            idx_uv = hu[huv]
            v1b, B1b, ly1b = drop_front_vec(mv[idx_uv], mB[idx_uv], mly[idx_uv])
            _try_uv(idx_uv, u1[huv], A1[huv], lx1[huv], v1b, B1b, ly1b, TAG_DF_UV)
        hu2 = np.flatnonzero(lx1 > 0)
        if len(hu2) > 0:
            u2, A2, lx2 = drop_front_vec(u1[hu2], A1[hu2], lx1[hu2])
            _try_u(hu[hu2], u2, A2, lx2, TAG_DF_U2)

    hv = np.flatnonzero(mly > 0)
    if len(hv) > 0:
        v1, B1, ly1 = drop_front_vec(mv[hv], mB[hv], mly[hv])
        if is_canon:
            ch0 = (mv[hv] & np.uint32(3)).astype(np.uint8)
            same_v = ((mB[hv] & np.uint16(2)) == 0) & (((cs_uhx[hv] >> ch0) & np.uint8(1)) != 0)
            _try_v(hv, v1, B1, ly1, TAG_DF_V, same_mask=same_v)
        else:
            _try_v(hv, v1, B1, ly1, TAG_DF_V)
        hv2 = np.flatnonzero(ly1 > 0)
        if len(hv2) > 0:
            idx_v2 = hv[hv2]
            v2, B2, ly2 = drop_front_vec(v1[hv2], B1[hv2], ly1[hv2])
            if is_canon:
                c0 = (mv[idx_v2] & np.uint32(3)).astype(np.uint8)
                c1 = ((mv[idx_v2] >> np.uint32(2)) & np.uint32(3)).astype(np.uint8)
                same_v2 = ((mB[idx_v2] & np.uint16(6)) == 0) & (((cs_uhx[idx_v2] >> c0) & np.uint8(1)) != 0) & (((cs_uhx[idx_v2] >> c1) & np.uint8(1)) != 0)
                _try_v(idx_v2, v2, B2, ly2, TAG_DF_V2, same_mask=same_v2)
            else:
                _try_v(idx_v2, v2, B2, ly2, TAG_DF_V2)

    # del_int_0(1..max_int0_pos) on u and v with identity-permutation fast-skip!
    if max_int0_pos > 0:
        max_lx = min(int(mlx.max()), max_int0_pos + 1)
        max_ly = min(int(mly.max()), max_int0_pos + 1)
        sum_ok = (mlx_i + mly_i) <= (MAX_L + 1)
        for pos in range(1, max_lx):
            pbit = np.uint16(1 << pos)
            iu0 = np.flatnonzero(sum_ok & (mlx > pos) & ((mA & pbit) == 0))
            if len(iu0) > 0:
                ud, Ad, lxd = del_pos_vec(mu[iu0], mA[iu0], mlx[iu0], pos)
                if is_canon:
                    ch_del = ((mu[iu0] >> np.uint32(2 * pos)) & np.uint32(3)).astype(np.uint8)
                    prev_cs = CHARSET6[pos, mu[iu0] & np.uint32((1 << (2 * pos)) - 1)]
                    same_u = ((mA[iu0] & np.uint16(1)) == 0) & (((prev_cs >> ch_del) & np.uint8(1)) != 0)
                    _try_u(iu0, ud, Ad, lxd, TAG_INT0_U + pos, same_mask=same_u)
                else:
                    _try_u(iu0, ud, Ad, lxd, TAG_INT0_U + pos)
        for pos in range(1, max_ly):
            pbit = np.uint16(1 << pos)
            iv0 = np.flatnonzero(sum_ok & (mly > pos) & ((mB & pbit) == 0))
            if len(iv0) > 0:
                vd, Bd, lyd = del_pos_vec(mv[iv0], mB[iv0], mly[iv0], pos)
                if is_canon:
                    ch_del = ((mv[iv0] >> np.uint32(2 * pos)) & np.uint32(3)).astype(np.uint8)
                    prev_cs = cs_uhx[iv0] | CHARSET6[pos, mv[iv0] & np.uint32((1 << (2 * pos)) - 1)]
                    same_v = ((mB[iv0] & np.uint16(1)) == 0) & (((prev_cs >> ch_del) & np.uint8(1)) != 0)
                    _try_v(iv0, vd, Bd, lyd, TAG_INT0_V + pos, same_mask=same_v)
                else:
                    _try_v(iv0, vd, Bd, lyd, TAG_INT0_V + pos)

    if top3:
        return (b0_id, b1_id, b2_id, b0_tag, b1_tag, b2_tag) if want_tags else (b0_id, b1_id, b2_id)
    return (b0_id, b0_tag) if want_tags else b0_id


def _resolve_chain_only(mu, mA, mlx, mhx, mv, mB, mly, mhy, mid, mvf, muf, ht_k, ht_v):
    nm = len(mlx)
    res = np.full(nm, NOT_FOUND, dtype=np.uint32)
    if nm == 0:
        return res
    act = np.arange(nm, dtype=np.int32)
    cu, cA, clx, chx = mu.copy(), mA.copy(), mlx.copy(), mhx
    cv, cB, cly, chy = mv.copy(), mB.copy(), mly.copy(), mhy
    cid, cvf, cuf = mid, mvf, muf
    while len(act) > 0:
        nz = (clx + cly) > 0
        if not np.all(nz):
            z0 = np.flatnonzero(~nz)
            z8 = np.zeros(len(z0), dtype=np.uint8)
            zk = pack_canon_vec(cu[z0], cA[z0], clx[z0], chx[z0], cv[z0], cB[z0], cly[z0], chy[z0], cid[z0], z8, z8)
            res[act[z0]] = ht_lookup(ht_k, ht_v, zk)
            act = act[nz]
            cu = cu[nz]; cA = cA[nz]; clx = clx[nz]; chx = chx[nz]
            cv = cv[nz]; cB = cB[nz]; cly = cly[nz]; chy = chy[nz]
            cid = cid[nz]; cvf = cvf[nz]; cuf = cuf[nz]
            if len(act) == 0: break
        cu, cA, clx, cv, cB, cly = coarsen_one_vec(cu, cA, clx, cv, cB, cly)
        ok = (clx <= MAX_SIDE) & (cly <= MAX_SIDE) & ((clx.astype(np.int32) + cly.astype(np.int32)) <= MAX_L)
        if np.any(ok):
            oi = np.flatnonzero(ok)
            ck = pack_canon_vec(cu[oi], cA[oi], clx[oi], chx[oi], cv[oi], cB[oi], cly[oi], chy[oi], cid[oi], cvf[oi], cuf[oi])
            lk = ht_lookup(ht_k, ht_v, ck)
            fnd = (lk != NOT_FOUND)
            if np.any(fnd):
                res[act[oi[fnd]]] = lk[fnd]
                keep = np.ones(len(act), dtype=np.bool_)
                keep[oi[fnd]] = False
                act = act[keep]
                cu = cu[keep]; cA = cA[keep]; clx = clx[keep]; chx = chx[keep]
                cv = cv[keep]; cB = cB[keep]; cly = cly[keep]; chy = chy[keep]
                cid = cid[keep]; cvf = cvf[keep]; cuf = cuf[keep]
    assert np.all(res != NOT_FOUND)
    return res


def _resolve_coarsenings_core(mu, mA, mlx, mhx, mv, mB, mly, mhy, mid, mvf, muf,
                              ht_k, ht_v, v_arr, top3=False, want_tags=False, is_canon=False, max_int0_pos=5, max_cstep=MAX_CSTEP):
    nm = len(mlx)
    if nm == 0:
        e32 = np.empty(0, dtype=np.uint32); e8 = np.empty(0, dtype=np.uint8)
        if top3:
            return (e32, e32, e32, e8, e8, e8) if want_tags else (e32, e32, e32)
        return (e32, e8) if want_tags else e32

    res1 = _resolve_1step_scan(mu, mA, mlx, mhx, mv, mB, mly, mhy, mid, mvf, muf,
                               ht_k, ht_v, v_arr, check_exact=False, top3=top3, want_tags=want_tags,
                               is_canon=is_canon, max_int0_pos=max_int0_pos)
    if top3:
        if want_tags: b0, b1, b2, t0, t1, t2 = res1
        else:         b0, b1, b2 = res1; t0 = t1 = t2 = None
    else:
        if want_tags: b0, t0 = res1; b1 = b2 = t1 = t2 = None
        else:         b0 = res1; b1 = b2 = t0 = t1 = t2 = None

    still = np.flatnonzero(b0 == NOT_FOUND)
    if len(still) > 0 and max_int0_pos > 0 and max_cstep > 0:
        act = still
        cu, cA, clx = mu[act].copy(), mA[act].copy(), mlx[act].copy()
        cv, cB, cly = mv[act].copy(), mB[act].copy(), mly[act].copy()
        for c_step in range(1, max_cstep + 1):
            nz = (clx.astype(np.int32) + cly.astype(np.int32)) > 0
            if not np.any(nz): break
            if not np.all(nz):
                act = act[nz]
                cu = cu[nz]; cA = cA[nz]; clx = clx[nz]
                cv = cv[nz]; cB = cB[nz]; cly = cly[nz]
            cu, cA, clx, cv, cB, cly = coarsen_one_vec(cu, cA, clx, cv, cB, cly)
            rsub = _resolve_1step_scan(
                cu, cA, clx, mhx[act], cv, cB, cly, mhy[act], mid[act], mvf[act], muf[act],
                ht_k, ht_v, v_arr, check_exact=True, top3=top3, want_tags=want_tags, is_canon=False, max_int0_pos=max_int0_pos
            )
            if top3:
                if want_tags: s0, s1, s2, st0, st1, st2 = rsub
                else:         s0, s1, s2 = rsub; st0 = st1 = st2 = None
            else:
                if want_tags: s0, st0 = rsub; s1 = s2 = st1 = st2 = None
                else:         s0 = rsub; s1 = s2 = st0 = st1 = st2 = None
            fnd = (s0 != NOT_FOUND)
            if np.any(fnd):
                gi = act[fnd]
                off = np.uint8(100 * c_step)
                b0[gi] = s0[fnd]
                if want_tags: t0[gi] = (off + st0[fnd]).astype(np.uint8)
                if top3:
                    f1 = s1[fnd] != NOT_FOUND
                    if np.any(f1):
                        g1 = gi[f1]; b1[g1] = s1[fnd][f1]
                        if want_tags: t1[g1] = (off + st1[fnd][f1]).astype(np.uint8)
                    f2 = s2[fnd] != NOT_FOUND
                    if np.any(f2):
                        g2 = gi[f2]; b2[g2] = s2[fnd][f2]
                        if want_tags: t2[g2] = (off + st2[fnd][f2]).astype(np.uint8)
                keep = ~fnd
                if not np.any(keep): break
                act = act[keep]
                cu = cu[keep]; cA = cA[keep]; clx = clx[keep]
                cv = cv[keep]; cB = cB[keep]; cly = cly[keep]

    still = np.flatnonzero(b0 == NOT_FOUND)
    if len(still) > 0:
        b0[still] = _resolve_chain_only(
            mu[still], mA[still], mlx[still], mhx[still],
            mv[still], mB[still], mly[still], mhy[still],
            mid[still], mvf[still], muf[still], ht_k, ht_v
        )
        if want_tags:
            t0[still] = np.uint8(TAG_CHAIN)

    assert np.all(b0 != NOT_FOUND)
    if top3:
        m1 = (b1 == NOT_FOUND)
        if np.any(m1):
            b1[m1] = b0[m1]
            if want_tags: t1[m1] = t0[m1]
        m2 = (b2 == NOT_FOUND)
        if np.any(m2):
            b2[m2] = b1[m2]
            if want_tags: t2[m2] = t1[m2]
        return (b0, b1, b2, t0, t1, t2) if want_tags else (b0, b1, b2)
    return (b0, t0) if want_tags else b0


def resolve_batch_top3(st, ht_k, ht_v, v_arr, want_tags=False, max_int0_pos=5):
    u, A, lx, hx, v, B, ly, hy, in_down, vf, uf = st
    m = len(lx)
    d0 = np.full(m, NOT_FOUND, dtype=np.uint32)
    d1 = np.full(m, NOT_FOUND, dtype=np.uint32)
    d2 = np.full(m, NOT_FOUND, dtype=np.uint32)
    t0 = np.full(m, TAG_EXACT, dtype=np.uint8) if want_tags else None
    t1 = np.full(m, TAG_EXACT, dtype=np.uint8) if want_tags else None
    t2 = np.full(m, TAG_EXACT, dtype=np.uint8) if want_tags else None

    in_box = (lx <= MAX_SIDE) & (ly <= MAX_SIDE) & ((lx.astype(np.int32) + ly.astype(np.int32)) <= MAX_L)
    ibi = np.flatnonzero(in_box)
    if len(ibi) > 0:
        ib_k = pack_canon_vec(u[ibi], A[ibi], lx[ibi], hx[ibi], v[ibi], B[ibi], ly[ibi], hy[ibi], in_down[ibi], vf[ibi], uf[ibi])
        hit = ht_lookup(ht_k, ht_v, ib_k)
        fnd = (hit != NOT_FOUND)
        if np.any(fnd):
            hi = ibi[fnd]; hh = hit[fnd]
            d0[hi] = hh; d1[hi] = hh; d2[hi] = hh
        ms = ~fnd
        if np.any(ms):
            mi = ibi[ms]
            uu, uA, ulx, uhx, uv, uB, uly, uhy, uid, uvf, uuf = unpack_keys_vec(ib_k[ms])
            res = _resolve_coarsenings_core(uu, uA, ulx, uhx, uv, uB, uly, uhy, uid, uvf, uuf,
                                            ht_k, ht_v, v_arr, top3=True, want_tags=want_tags,
                                            is_canon=True, max_int0_pos=max_int0_pos)
            if want_tags:
                r0, r1, r2, rt0, rt1, rt2 = res
                d0[mi] = r0; d1[mi] = r1; d2[mi] = r2
                t0[mi] = rt0; t1[mi] = rt1; t2[mi] = rt2
            else:
                r0, r1, r2 = res
                d0[mi] = r0; d1[mi] = r1; d2[mi] = r2

    oob = np.flatnonzero(~in_box)
    if len(oob) > 0:
        res_o = _resolve_coarsenings_core(
            u[oob], A[oob], lx[oob], hx[oob], v[oob], B[oob], ly[oob], hy[oob],
            in_down[oob], vf[oob], uf[oob], ht_k, ht_v, v_arr, top3=True, want_tags=want_tags,
            is_canon=False, max_int0_pos=max_int0_pos
        )
        if want_tags:
            r0, r1, r2, rt0, rt1, rt2 = res_o
            d0[oob] = r0; d1[oob] = r1; d2[oob] = r2
            t0[oob] = rt0; t1[oob] = rt1; t2[oob] = rt2
        else:
            r0, r1, r2 = res_o
            d0[oob] = r0; d1[oob] = r1; d2[oob] = r2

    assert np.all(d0 != NOT_FOUND)
    if want_tags:
        p0 = d0 | (t0.astype(np.uint32) << np.uint32(24))
        p1 = d1 | (t1.astype(np.uint32) << np.uint32(24))
        p2 = d2 | (t2.astype(np.uint32) << np.uint32(24))
        return p0, p1, p2
    return d0, d1, d2


def build_csr_graph_top3_chunked(states, ht_k, ht_v, v_arr, want_tags=False, max_int0_pos=5):
    """
    Zero-copy chunked CSR graph packing (dst | (tag << 24)) into per-chunk uint32
    arrays (p0_c, p1_c, p2_c). Eliminates full-array concatenation copies (-160 MB RAM).
    """
    N = len(states)
    assert N < (1 << 24), "Packed dst requires N < 2^24"
    s_bounds = [0]
    lptr_c, p0_c, p1_c, p2_c, ec_c = [], [], [], [], []
    tot_edges = 0
    for s0 in range(0, N, CHUNK):
        s1 = min(N, s0 + CHUNK)
        m = s1 - s0
        src, ec_b, st = step_batch_raw(states[s0:s1])
        c0, c1, c2 = resolve_batch_top3(st, ht_k, ht_v, v_arr, want_tags=want_tags, max_int0_pos=max_int0_pos)
        order = np.argsort(src, kind='mergesort')
        src_s = src[order]
        lptr = np.zeros(m + 1, dtype=np.uint32)
        lptr[1:] = np.bincount(src_s, minlength=m).astype(np.uint32)
        np.cumsum(lptr, out=lptr)
        s_bounds.append(s1)
        lptr_c.append(lptr)
        p0_c.append(c0[order])
        p1_c.append(c1[order])
        p2_c.append(c2[order])
        ec_c.append(ec_b[order])
        tot_edges += len(src)
    return s_bounds, lptr_c, p0_c, p1_c, p2_c, ec_c, tot_edges


def repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c):
    """In-place swap of the lowest-v packed (dst | (tag << 24)) entry into p0_c."""
    for k in range(len(p0_c)):
        x0 = p0_c[k]; x1 = p1_c[k]; x2 = p2_c[k]
        v0 = v[x0 & DST_MASK]; v1 = v[x1 & DST_MASK]; v2 = v[x2 & DST_MASK]
        s1 = v1 < v0
        if np.any(s1):
            nx0 = np.where(s1, x1, x0)
            x1 = np.where(s1, x0, x1)
            v0 = np.where(s1, v1, v0)
            x0 = nx0
        s2 = v2 < v0
        if np.any(s2):
            nx0 = np.where(s2, x2, x0)
            x2 = np.where(s2, x0, x2)
            x0 = nx0
        p0_c[k] = x0; p1_c[k] = x1; p2_c[k] = x2


def _resolve_2op_v_batch(st, ht_k, ht_v, v_arr):
    """
    Ultra-fast cheap 2-op (exact + df_u + df_v + chain) value resolver for
    1-step Bellman lookahead of candidate states.
    """
    u, A, lx, hx, v, B, ly, hy, in_down, vf, uf = st
    m = len(lx)
    out_v = np.empty(m, dtype=np.float64)
    if m == 0:
        return out_v

    def _scan_2op_canon(mu, mA, mlx, mhx, mv, mB, mly, mhy, mid, mvf, muf, is_canon):
        nm = len(mlx)
        bv = np.full(nm, np.inf, dtype=np.float64)
        mlx_i = mlx.astype(np.int32); mly_i = mly.astype(np.int32)
        mu_lo = mu & np.uint32(0xFFF); mv_lo = mv & np.uint32(0xFFF)
        lu1 = np.minimum(mlx_i, 6); lv1 = np.minimum(mly_i, 6)
        has_uhi = int(mlx_i.max()) > 6
        has_vhi = int(mly_i.max()) > 6
        if has_uhi:
            mu_hi = (mu >> np.uint32(12)) & np.uint32(0xFFF)
            lu2 = np.maximum(mlx_i - 6, 0)
        if has_vhi:
            mv_hi = (mv >> np.uint32(12)) & np.uint32(0xFFF)
            lv2 = np.maximum(mly_i - 6, 0)
        fidx = (mvf.astype(np.int32) << 4) | muf.astype(np.int32)
        p_tail_u = []; p_head_v = []; abs_all = []
        for d in range(4):
            phx = FH_HX[d][mhx]; phy = FH_HY[d][mhy]
            pu = F6_ULO[d][lu1, mu_lo]
            if has_uhi: pu = np.minimum(pu, F6_UHI[d][lu2, mu_hi])
            pv = F6_VLO[d][lv1, mv_lo]
            if has_vhi: pv = np.minimum(pv, F6_VHI[d][lv2, mv_hi])
            p_hx_hy = np.minimum(phx, phy)
            p_tail_u.append(np.minimum(p_hx_hy, pv))
            p_head_v.append(np.minimum(p_hx_hy, pu))
            abs_all.append(ABS_D[d][fidx])

        fixed_hi = None
        if is_canon:
            fixed_hi = (
                (mhx.astype(np.uint64) << np.uint64(36))
                | (mhy.astype(np.uint64) << np.uint64(41))
                | (mid.astype(np.uint64) << np.uint64(53))
                | (mvf.astype(np.uint64) << np.uint64(54))
                | (muf.astype(np.uint64) << np.uint64(58))
            )

        hu = np.flatnonzero(mlx > 0)
        if len(hu) > 0:
            u1, A1, lx1 = drop_front_vec(mu[hu], mA[hu], mlx[hu])
            tly = mly[hu]
            ok = (lx1 <= MAX_SIDE) & (tly <= MAX_SIDE) & ((lx1.astype(np.int32) + tly.astype(np.int32)) <= MAX_L)
            if np.any(ok):
                if not np.all(ok):
                    hu = hu[ok]; u1 = u1[ok]; A1 = A1[ok]; lx1 = lx1[ok]; tly = tly[ok]
                if is_canon:
                    same_u = (mlx[hu] > 1) & ((mA[hu] & np.uint16(2)) == 0) & (((mu[hu] >> np.uint32(2)) & np.uint32(3)) == 0)
                    tk = np.empty(len(hu), dtype=np.uint64)
                    si = np.flatnonzero(same_u); di = np.flatnonzero(~same_u)
                    if len(si) > 0:
                        gi = hu[si]
                        tk[si] = _pack_direct_hi(u1[si], A1[si], lx1[si], mv[gi], mB[gi], tly[si], fixed_hi[gi])
                    if len(di) > 0:
                        gi = hu[di]
                        tk[di] = pack_canon_fast_u(
                            u1[di], A1[di], lx1[di], mv[gi], mB[gi], tly[di], mhx[gi], mhy[gi], mid[gi], mvf[gi], muf[gi],
                            (p_tail_u[0][gi], p_tail_u[1][gi], p_tail_u[2][gi], p_tail_u[3][gi]),
                            (abs_all[0][gi], abs_all[1][gi], abs_all[2][gi], abs_all[3][gi])
                        )
                else:
                    tk = pack_canon_fast_u(
                        u1, A1, lx1, mv[hu], mB[hu], tly, mhx[hu], mhy[hu], mid[hu], mvf[hu], muf[hu],
                        (p_tail_u[0][hu], p_tail_u[1][hu], p_tail_u[2][hu], p_tail_u[3][hu]),
                        (abs_all[0][hu], abs_all[1][hu], abs_all[2][hu], abs_all[3][hu])
                    )
                lk = ht_lookup(ht_k, ht_v, tk)
                fnd = (lk != NOT_FOUND)
                if np.any(fnd):
                    bv[hu[fnd]] = v_arr[lk[fnd]]

        hv = np.flatnonzero(mly > 0)
        if len(hv) > 0:
            v1, B1, ly1 = drop_front_vec(mv[hv], mB[hv], mly[hv])
            tlx = mlx[hv]
            ok = (tlx <= MAX_SIDE) & (ly1 <= MAX_SIDE) & ((tlx.astype(np.int32) + ly1.astype(np.int32)) <= MAX_L)
            if np.any(ok):
                if not np.all(ok):
                    hv = hv[ok]; v1 = v1[ok]; B1 = B1[ok]; ly1 = ly1[ok]; tlx = tlx[ok]
                if is_canon:
                    cs_uhx = CHARSET6[lu1[hv], mu_lo[hv]] | CS_H[mhx[hv]]
                    if has_uhi: cs_uhx = cs_uhx | CHARSET6[lu2[hv], mu_hi[hv]]
                    ch0 = (mv[hv] & np.uint32(3)).astype(np.uint8)
                    same_v = ((mB[hv] & np.uint16(2)) == 0) & (((cs_uhx >> ch0) & np.uint8(1)) != 0)
                    tk = np.empty(len(hv), dtype=np.uint64)
                    si = np.flatnonzero(same_v); di = np.flatnonzero(~same_v)
                    if len(si) > 0:
                        gi = hv[si]
                        tk[si] = _pack_direct_hi(mu[gi], mA[gi], tlx[si], v1[si], B1[si], ly1[si], fixed_hi[gi])
                    if len(di) > 0:
                        gi = hv[di]
                        tk[di] = pack_canon_fast_v(
                            mu[gi], mA[gi], tlx[di], v1[di], B1[di], ly1[di],
                            mhx[gi], mhy[gi], mid[gi], mvf[gi], muf[gi],
                            (p_head_v[0][gi], p_head_v[1][gi], p_head_v[2][gi], p_head_v[3][gi]),
                            (abs_all[0][gi], abs_all[1][gi], abs_all[2][gi], abs_all[3][gi])
                        )
                else:
                    tk = pack_canon_fast_v(
                        mu[hv], mA[hv], tlx, v1, B1, ly1, mhx[hv], mhy[hv], mid[hv], mvf[hv], muf[hv],
                        (p_head_v[0][hv], p_head_v[1][hv], p_head_v[2][hv], p_head_v[3][hv]),
                        (abs_all[0][hv], abs_all[1][hv], abs_all[2][hv], abs_all[3][hv])
                    )
                lk = ht_lookup(ht_k, ht_v, tk)
                fnd = (lk != NOT_FOUND)
                if np.any(fnd):
                    fi = hv[fnd]; fv = v_arr[lk[fnd]]
                    bv[fi] = np.minimum(bv[fi], fv)

        still = np.flatnonzero(np.isinf(bv))
        if len(still) > 0:
            cid = _resolve_chain_only(
                mu[still], mA[still], mlx[still], mhx[still],
                mv[still], mB[still], mly[still], mhy[still],
                mid[still], mvf[still], muf[still], ht_k, ht_v
            )
            bv[still] = v_arr[cid]
        return bv

    in_box = (lx <= MAX_SIDE) & (ly <= MAX_SIDE) & ((lx.astype(np.int32) + ly.astype(np.int32)) <= MAX_L)
    ibi = np.flatnonzero(in_box)
    if len(ibi) > 0:
        ib_k = pack_canon_vec(u[ibi], A[ibi], lx[ibi], hx[ibi], v[ibi], B[ibi], ly[ibi], hy[ibi], in_down[ibi], vf[ibi], uf[ibi])
        hit = ht_lookup(ht_k, ht_v, ib_k)
        fnd = (hit != NOT_FOUND)
        if np.any(fnd):
            out_v[ibi[fnd]] = v_arr[hit[fnd]]
        ms = ~fnd
        if np.any(ms):
            mi = ibi[ms]
            uk, inv = np.unique(ib_k[ms], return_inverse=True)
            uu, uA, ulx, uhx, uv, uB, uly, uhy, uid, uvf, uuf = unpack_keys_vec(uk)
            uv_res = _scan_2op_canon(uu, uA, ulx, uhx, uv, uB, uly, uhy, uid, uvf, uuf, is_canon=True)
            out_v[mi] = uv_res[inv]

    oob = np.flatnonzero(~in_box)
    if len(oob) > 0:
        uo, Ao, lxo, hxo = u[oob], A[oob], lx[oob], hx[oob]
        vo, Bo, lyo, hyo = v[oob], B[oob], ly[oob], hy[oob]
        ido, vfo, ufo = in_down[oob], vf[oob], uf[oob]
        k1 = uo.astype(np.uint64) | (vo.astype(np.uint64) << np.uint64(24)) | (Ao.astype(np.uint64) << np.uint64(48))
        k2 = (
            Bo.astype(np.uint64)
            | (lxo.astype(np.uint64) << np.uint64(12))
            | (lyo.astype(np.uint64) << np.uint64(16))
            | (hxo.astype(np.uint64) << np.uint64(20))
            | (hyo.astype(np.uint64) << np.uint64(25))
            | (ido.astype(np.uint64) << np.uint64(30))
            | (vfo.astype(np.uint64) << np.uint64(31))
            | (ufo.astype(np.uint64) << np.uint64(35))
        )
        ok128 = np.empty(len(oob), dtype=[('a', np.uint64), ('b', np.uint64)])
        ok128['a'] = k1; ok128['b'] = k2
        _, uidx, oinv = np.unique(ok128, return_index=True, return_inverse=True)
        ov_res = _scan_2op_canon(
            uo[uidx], Ao[uidx], lxo[uidx], hxo[uidx], vo[uidx], Bo[uidx], lyo[uidx], hyo[uidx],
            ido[uidx], vfo[uidx], ufo[uidx], is_canon=False
        )
        out_v[oob] = ov_res[oinv]

    return out_v


# ---------------------------------------------------------------------------
# 7. Runtime Self-Audits (DP, S_4, Fast-Skip Canon, Covering, Tail)
# ---------------------------------------------------------------------------
def _dp_ref(mask, ch, h, c):
    if h == 0: return 0, 0, True
    R = [0] * (h + 1)
    for s in range(h - 1, -1, -1): R[s] = R[s + 1] - ((mask >> s) & 1)
    Rn = [R[0]]
    for s in range(h):
        cs = (ch >> (2 * s)) & 3
        Rn.append(R[s] + 1 if cs == c else max(R[s + 1], Rn[-1]))
    nm = 0
    for s in range(h):
        if Rn[s + 1] - Rn[s]: nm |= (1 << s)
    return nm, Rn[h] - R[h], (Rn[h - 1] < 0)


def run_self_audits():
    t0 = time.perf_counter()
    for h in range(5):
        n_m = 1 << h; n_c = 1 << (2 * h)
        ms = np.repeat(np.arange(n_m, dtype=np.uint16), n_c)
        cs = np.tile(np.arange(n_c, dtype=np.uint32), n_m)
        ln = np.full(len(ms), h, dtype=np.uint8)
        for c in range(4):
            nm, inc, r1n = dp_step_vec(ms, cs, ln, c)
            for idx in range(len(ms)):
                rm, ri, rr = _dp_ref(int(ms[idx]), int(cs[idx]), h, c)
                assert int(nm[idx]) == rm and int(inc[idx]) == ri
                if ri == 0: assert bool(r1n[idx]) == rr

    rng = np.random.default_rng(2026)
    M = 200
    lx = rng.integers(0, 7, size=M, dtype=np.uint8)
    ly = rng.integers(0, 7, size=M, dtype=np.uint8)
    u = rng.integers(0, 1 << 14, size=M, dtype=np.uint32) & ((np.uint32(1) << (lx.astype(np.uint32) << np.uint32(1))) - np.uint32(1))
    v = rng.integers(0, 1 << 14, size=M, dtype=np.uint32) & ((np.uint32(1) << (ly.astype(np.uint32) << np.uint32(1))) - np.uint32(1))
    A = (rng.integers(0, 1 << 7, size=M, dtype=np.uint16) & ((np.uint16(1) << lx.astype(np.uint16)) - np.uint16(1)))
    B = (rng.integers(0, 1 << 7, size=M, dtype=np.uint16) & ((np.uint16(1) << ly.astype(np.uint16)) - np.uint16(1)))
    u, A, lx = strip_lead1_vec(u, A, lx); v, B, ly = strip_lead1_vec(v, B, ly)
    hx = rng.integers(0, 25, size=M, dtype=np.uint8); hy = rng.integers(0, 25, size=M, dtype=np.uint8)
    idn = rng.integers(0, 2, size=M, dtype=np.uint8)
    vf = rng.integers(0, 16, size=M, dtype=np.uint8); uf = rng.integers(0, 15, size=M, dtype=np.uint8)
    k_base = pack_canon_vec(u, A, lx, hx, v, B, ly, hy, idn, vf, uf)
    for pidx in range(24):
        pi = np.full(M, pidx, dtype=np.uint8)
        u_m = (np.uint32(1) << (lx.astype(np.uint32) << np.uint32(1))) - np.uint32(1)
        v_m = (np.uint32(1) << (ly.astype(np.uint32) << np.uint32(1))) - np.uint32(1)
        up = (REMAP6[pi, u & np.uint32(0xFFF)].astype(np.uint32) | (REMAP6[pi, (u >> np.uint32(12)) & np.uint32(0xFFF)].astype(np.uint32) << np.uint32(12))) & u_m
        vp = (REMAP6[pi, v & np.uint32(0xFFF)].astype(np.uint32) | (REMAP6[pi, (v >> np.uint32(12)) & np.uint32(0xFFF)].astype(np.uint32) << np.uint32(12))) & v_m
        kp = pack_canon_vec(up, A, lx, REMAP_H[pi, hx], vp, B, ly, REMAP_H[pi, hy], idn, REMAP_FORB[pi, vf], REMAP_FORB[pi, uf])
        assert np.array_equal(k_base, kp)

    # Audit fast-skip equivalence on canonical keys (df_u, df_v, df_v^2)
    cu, cA, clx, chx, cv, cB, cly, chy, cid, cvf, cuf = unpack_keys_vec(k_base)
    fhi = (
        (chx.astype(np.uint64) << np.uint64(36)) | (chy.astype(np.uint64) << np.uint64(41))
        | (cid.astype(np.uint64) << np.uint64(53)) | (cvf.astype(np.uint64) << np.uint64(54))
        | (cuf.astype(np.uint64) << np.uint64(58))
    )
    clx_i = clx.astype(np.int32)
    cs_uhx = CHARSET6[np.minimum(clx_i, 6), cu & np.uint32(0xFFF)] | CHARSET6[np.maximum(clx_i - 6, 0), (cu >> np.uint32(12)) & np.uint32(0xFFF)] | CS_H[chx]
    hu = np.flatnonzero(clx > 0)
    if len(hu) > 0:
        u1, A1, lx1 = drop_front_vec(cu[hu], cA[hu], clx[hu])
        su = np.flatnonzero((clx[hu] > 1) & ((cA[hu] & np.uint16(2)) == 0) & (((cu[hu] >> np.uint32(2)) & np.uint32(3)) == 0))
        if len(su) > 0:
            gi = hu[su]
            assert np.array_equal(_pack_direct_hi(u1[su], A1[su], lx1[su], cv[gi], cB[gi], cly[gi], fhi[gi]),
                                  pack_canon_vec(u1[su], A1[su], lx1[su], chx[gi], cv[gi], cB[gi], cly[gi], chy[gi], cid[gi], cvf[gi], cuf[gi]))
    hv = np.flatnonzero(cly > 0)
    if len(hv) > 0:
        v1, B1, ly1 = drop_front_vec(cv[hv], cB[hv], cly[hv])
        sv = np.flatnonzero(((cB[hv] & np.uint16(2)) == 0) & (((cs_uhx[hv] >> (cv[hv] & np.uint32(3)).astype(np.uint8)) & np.uint8(1)) != 0))
        if len(sv) > 0:
            gi = hv[sv]
            assert np.array_equal(_pack_direct_hi(cu[gi], cA[gi], clx[gi], v1[sv], B1[sv], ly1[sv], fhi[gi]),
                                  pack_canon_vec(cu[gi], cA[gi], clx[gi], chx[gi], v1[sv], B1[sv], ly1[sv], chy[gi], cid[gi], cvf[gi], cuf[gi]))
        hv2 = np.flatnonzero(ly1 > 0)
        if len(hv2) > 0:
            iv2 = hv[hv2]; v2, B2, ly2 = drop_front_vec(v1[hv2], B1[hv2], ly1[hv2])
            c0 = (cv[iv2] & np.uint32(3)).astype(np.uint8); c1 = ((cv[iv2] >> np.uint32(2)) & np.uint32(3)).astype(np.uint8)
            sv2 = np.flatnonzero(((cB[iv2] & np.uint16(6)) == 0) & (((cs_uhx[iv2] >> c0) & np.uint8(1)) != 0) & (((cs_uhx[iv2] >> c1) & np.uint8(1)) != 0))
            if len(sv2) > 0:
                gi = iv2[sv2]
                assert np.array_equal(_pack_direct_hi(cu[gi], cA[gi], clx[gi], v2[sv2], B2[sv2], ly2[sv2], fhi[gi]),
                                      pack_canon_vec(cu[gi], cA[gi], clx[gi], chx[gi], v2[sv2], B2[sv2], ly2[sv2], chy[gi], cid[gi], cvf[gi], cuf[gi]))

    # Audit 3: 300 random (10,10) covering trials exercising drop_front + del_int_0 + base0_relax
    init_k = pack_canon_vec(
        np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16), np.array([0], dtype=np.uint8),
        np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16),
        np.array([0], dtype=np.uint8), np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint8),
        np.array([0], dtype=np.uint8), np.array([0], dtype=np.uint8)
    )
    for _ in range(300):
        X = rng.integers(0, 4, size=10); Y = rng.integers(0, 4, size=10)
        L = [[0] * 11 for _ in range(11)]
        for i in range(1, 11):
            for j in range(1, 11):
                L[i][j] = L[i - 1][j - 1] + 1 if X[i - 1] == Y[j - 1] else max(L[i - 1][j], L[i][j - 1])
        moves = []
        i, j = 10, 10
        while i > 0 or j > 0:
            if i > 0 and L[i - 1][j] == L[i][j]: moves.append((0, int(X[i - 1]))); i -= 1
            elif i > 0 and j > 0 and X[i - 1] == Y[j - 1] and L[i - 1][j - 1] + 1 == L[i][j]: moves.append((2, int(X[i - 1]))); i -= 1; j -= 1
            else: moves.append((1, int(Y[j - 1]))); j -= 1
        moves.reverse()
        while moves and moves[-1][0] != 2: moves.pop()
        cur = init_k; perm = [0, 1, 2, 3]
        for mt, ch in moves:
            ch_c = perm[ch]
            _, ec, st = step_batch_raw(cur)
            u, A, lx, hx, v, B, ly, hy, idn, vf, uf = st
            found_i = -1
            for k_i in range(len(ec)):
                e = int(ec[k_i])
                emt = 0 if e < 6 else (1 if e < 12 else 2)
                if emt != mt: continue
                ech = int(H_LAST[hx[k_i]]) if mt != 1 else int(H_LAST[hy[k_i]])
                if ech == ch_c: found_i = k_i; break
            assert found_i >= 0
            nu = u[found_i:found_i + 1]; nA = A[found_i:found_i + 1]; nlx = lx[found_i:found_i + 1]
            nhx = hx[found_i:found_i + 1]; nv = v[found_i:found_i + 1]; nB = B[found_i:found_i + 1]
            nly = ly[found_i:found_i + 1]; nhy = hy[found_i:found_i + 1]
            nid = idn[found_i:found_i + 1]; nvf = vf[found_i:found_i + 1]; nuf = uf[found_i:found_i + 1]
            for _ in range(int(rng.integers(0, 3))):
                cands = []
                lx0 = int(nlx[0]); ly0 = int(nly[0]); A0 = int(nA[0]); B0 = int(nB[0])
                if lx0 > 0: cands.append(('dfu', 0))
                if ly0 > 0: cands.append(('dfv', 0))
                for pos in range(1, lx0):
                    if ((A0 >> pos) & 1) == 0: cands.append(('iu0', pos))
                for pos in range(1, ly0):
                    if ((B0 >> pos) & 1) == 0: cands.append(('iv0', pos))
                if not cands: break
                op, pos = cands[int(rng.integers(0, len(cands)))]
                if op == 'dfu': nu, nA, nlx = drop_front_vec(nu, nA, nlx)
                elif op == 'dfv': nv, nB, nly = drop_front_vec(nv, nB, nly)
                elif op == 'iu0': nu, nA, nlx = del_pos_vec(nu, nA, nlx, pos)
                else: nv, nB, nly = del_pos_vec(nv, nB, nly, pos)
            if int(nlx[0]) == 0 and int(nly[0]) == 0 and int(rng.integers(0, 4)) == 0:
                nvf = np.zeros(1, dtype=np.uint8); nuf = np.zeros(1, dtype=np.uint8)
            while int(nlx[0]) > MAX_SIDE or int(nly[0]) > MAX_SIDE or int(nlx[0]) + int(nly[0]) > MAX_L:
                nu, nA, nlx, nv, nB, nly = coarsen_one_vec(nu, nA, nlx, nv, nB, nly)
            cur = pack_canon_vec(nu, nA, nlx, nhx, nv, nB, nly, nhy, nid, nvf, nuf)
            cu, _, _, chx, cv, _, _, chy, _, cvf, cuf = unpack_keys_vec(cur)
            matched_p = None
            u_m = (1 << (2 * int(nlx[0]))) - 1; v_m = (1 << (2 * int(nly[0]))) - 1
            for pidx, p in enumerate(S4_PERMS):
                if (
                    ((int(REMAP6[pidx, int(nu[0]) & 0xFFF]) | (int(REMAP6[pidx, (int(nu[0]) >> 12) & 0xFFF]) << 12)) & u_m) == int(cu[0])
                    and ((int(REMAP6[pidx, int(nv[0]) & 0xFFF]) | (int(REMAP6[pidx, (int(nv[0]) >> 12) & 0xFFF]) << 12)) & v_m) == int(cv[0])
                    and int(REMAP_H[pidx, int(nhx[0])]) == int(chx[0])
                    and int(REMAP_H[pidx, int(nhy[0])]) == int(chy[0])
                    and int(REMAP_FORB[pidx, int(nvf[0])]) == int(cvf[0])
                    and int(REMAP_FORB[pidx, int(nuf[0])]) == int(cuf[0])
                ):
                    matched_p = p; break
            assert matched_p is not None
            perm = [matched_p[perm[d]] for d in range(4)]

    assert CX[0] + 3 * CX[1] < DC and CX[2] + CX[3] + 2 * CX[4] < DC and 4 * CX[5] < DC
    assert CY[0] + 3 * CY[1] < DC and CY[2] + CY[3] + 2 * CY[4] < DC and 4 * CY[5] < DC
    print(f"[audit] DP + S_4 + fast-skip + 300x(10,10) covering + tail OK in {time.perf_counter()-t0:.2f}s", file=sys.stderr, flush=True)


# ---------------------------------------------------------------------------
# 8. Unbiased Plain-BFS Seed, Power Iteration, Unified Perron-Sensitivity Prune-and-Regrow
# ---------------------------------------------------------------------------
def build_seed_bfs(K=12, DX=3, DY=3, HX=11, HY=11, cap_N=3_600_000):
    t0 = time.perf_counter()
    init_k = pack_canon_vec(
        np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16), np.array([0], dtype=np.uint8),
        np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16),
        np.array([0], dtype=np.uint8), np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint8),
        np.array([0], dtype=np.uint8), np.array([0], dtype=np.uint8)
    )
    B_M = 1 << 23
    B_MASK = np.uint64(B_M - 1)
    ht_k = np.full(B_M, EMPTY_KEY, dtype=np.uint64)
    states_chunks = [init_k]
    tot_n = 1
    h0 = ((init_k ^ (init_k >> np.uint64(30))) * HASH_MUL) & B_MASK
    ht_k[h0[0]] = init_k[0]
    frontier = init_k

    while len(frontier) > 0:
        if tot_n >= cap_N:
            break
        if len(frontier) > BFS_CHUNK:
            fh = (frontier ^ (frontier >> np.uint64(30))) * HASH_MUL
            frontier = frontier[np.argsort(fh)]
        new_parts = []
        for s0 in range(0, len(frontier), BFS_CHUNK):
            if tot_n >= cap_N:
                break
            _, _, st = step_batch_raw(frontier[s0:s0 + BFS_CHUNK])
            if len(st[0]) == 0: continue
            alive, u, A, lx, hx, v, B, ly, hy, idn, vf, uf = cap_state_vec(*st, K, DX, DY, HX, HY)
            if not np.any(alive): continue
            if not np.all(alive):
                u = u[alive]; A = A[alive]; lx = lx[alive]; hx = hx[alive]
                v = v[alive]; B = B[alive]; ly = ly[alive]; hy = hy[alive]
                idn = idn[alive]; vf = vf[alive]; uf = uf[alive]
            nk = np.unique(pack_canon_vec(u, A, lx, hx, v, B, ly, hy, idn, vf, uf))
            h = ((nk ^ (nk >> np.uint64(30))) * HASH_MUL) & B_MASK
            tk = ht_k[h]
            is_new = (tk == EMPTY_KEY)
            act = np.flatnonzero((tk != nk) & (~is_new))
            if len(act) > 0:
                qk = nk[act]; h = (h[act] + np.uint64(1)) & B_MASK
                while len(act) > 0:
                    tk = ht_k[h]; hit = (tk == qk); emp = (tk == EMPTY_KEY)
                    if np.any(emp): is_new[act[emp]] = True
                    cont = (~hit) & (~emp)
                    act = act[cont]; qk = qk[cont]; h = (h[cont] + np.uint64(1)) & B_MASK
            if np.any(is_new):
                add_k = nk[is_new]
                if tot_n + len(add_k) > cap_N:
                    need = cap_N - tot_n
                    hp = (add_k ^ (add_k >> np.uint64(30))) * HASH_MUL
                    add_k = add_k[np.argpartition(hp, need)[:need]]
                rk = add_k
                h = ((rk ^ (rk >> np.uint64(30))) * HASH_MUL) & B_MASK
                while len(rk) > 0:
                    emp = (ht_k[h] == EMPTY_KEY)
                    if np.any(emp): ht_k[h[emp]] = rk[emp]
                    miss = ~(ht_k[h] == rk)
                    rk = rk[miss]; h = (h[miss] + np.uint64(1)) & B_MASK
                new_parts.append(add_k)
                tot_n += len(add_k)
        if not new_parts: break
        frontier = np.concatenate(new_parts)
        states_chunks.append(frontier)
    del ht_k
    b0z = all_base0_zero_keys()
    states = np.unique(np.concatenate(states_chunks + [b0z]))
    init_pos = int(np.searchsorted(states, init_k[0]))
    states[0], states[init_pos] = states[init_pos], states[0]
    del states_chunks
    gc.collect()
    print(f"[seed] K={K} D={DX}/{DY} + {len(b0z)} base0_zero: N={len(states):,} in {time.perf_counter()-t0:.2f}s", file=sys.stderr, flush=True)
    return states


def make_float_weights(y_val):
    w = np.empty(48, dtype=np.float64)
    cxf = [c / DC for c in CX]; cyf = [c / DC for c in CY]
    for px in range(6): w[px] = cxf[px]
    for py in range(6): w[6 + py] = cyf[py]
    for px in range(6):
        for py in range(6):
            w[12 + px * 6 + py] = cxf[px] * cyf[py] * y_val
    return w


def power_v_and_u_chunked(s_bounds, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters, u_iters, packed=False):
    n_chunks = len(p0_c)
    nv = np.empty(N, dtype=np.float64)
    rho = 1.0
    for _ in range(p_iters):
        sv = float(v.sum()); snv = 0.0; mx = 0.0
        for k in range(n_chunks):
            a, z = s_bounds[k], s_bounds[k + 1]
            p0 = p0_c[k]
            if len(p0) == 0: nv[a:z] = 0.0; continue
            dc = (p0 & DST_MASK) if packed else p0
            ew = w_lut[ec_c[k]] * v[dc]
            lptr = lptr_c[k]
            deg = lptr[1:] - lptr[:-1]
            if np.all(deg > 0): row = np.add.reduceat(ew, lptr[:-1])
            else:
                nz = np.flatnonzero(deg > 0); row = np.zeros(z - a, dtype=np.float64)
                row[nz] = np.add.reduceat(ew, lptr[:-1][nz])
            nv[a:z] = row; snv += float(row.sum())
            rm = float(row.max())
            if rm > mx: mx = rm
        rho = snv / sv
        v[:] = nv * (1.0 / mx)

    if u_iters > 0:
        nu = np.empty(N, dtype=np.float64)
        for _ in range(u_iters):
            nu.fill(0.0)
            for k in range(n_chunks):
                a, z = s_bounds[k], s_bounds[k + 1]
                p0 = p0_c[k]
                if len(p0) == 0: continue
                lptr = lptr_c[k]
                deg = (lptr[1:] - lptr[:-1]).astype(np.int32)
                src_w = np.repeat(u[a:z], deg) * w_lut[ec_c[k]]
                dc = (p0 & DST_MASK) if packed else p0
                nu += np.bincount(dc, weights=src_w, minlength=N)
            u[:] = nu * (1.0 / float(nu.max()))

    rmin = 1e9; rmax = 0.0
    for k in range(n_chunks):
        a, z = s_bounds[k], s_bounds[k + 1]
        p0 = p0_c[k]
        if len(p0) == 0: continue
        dc = (p0 & DST_MASK) if packed else p0
        tv = w_lut[ec_c[k]] * v[dc]
        lptr = lptr_c[k]
        deg = lptr[1:] - lptr[:-1]
        if np.all(deg > 0): row = np.add.reduceat(tv, lptr[:-1])
        else:
            nz = np.flatnonzero(deg > 0); row = np.zeros(z - a, dtype=np.float64)
            row[nz] = np.add.reduceat(tv, lptr[:-1][nz])
        ratios = row / v[a:z]
        rm0 = float(ratios.min()); rm1 = float(ratios.max())
        if rm0 < rmin: rmin = rm0
        if rm1 > rmax: rmax = rm1
    return rho, rmin, rmax


def prune_and_regrow_lookahead(states, ht_k, ht_v, v, u, w_lut, rho_cur, target_N, pre_frac, exp_frac):
    """
    Unified first-order Perron sensitivity + cheap 2-op 1-step Bellman lookahead:
      - Existing state s:   u[s] * max(0, v[coarsen(s)] - v[s])
      - New candidate c:    u_in[c] * max(0, v[coarsen_5op(c)] - v_est(c))
      where v_est(c) = (1/rho) * sum_e w_e * v_2op(step(c, e)) and warm_v[c] = min(vc, v_est).
    Ranks existing and new states on the EXACT same Perron-gradient scale (zero arbitrary quota!).
    """
    t0 = time.perf_counter()
    N = len(states)
    se = np.empty(N, dtype=np.float64)
    for s0 in range(0, N, CHUNK):
        s1 = min(N, s0 + CHUNK)
        uc, Ac, lxc, hxc, vc, Bc, lyc, hyc, idc, vfc, ufc = unpack_keys_vec(states[s0:s1])
        prot = (lxc.astype(np.int32) + lyc.astype(np.int32)) <= PROTECT_L
        sc = np.full(s1 - s0, 1e9, dtype=np.float64)
        np_idx = np.flatnonzero(~prot)
        if len(np_idx) > 0:
            bdst = _resolve_coarsenings_core(
                uc[np_idx], Ac[np_idx], lxc[np_idx], hxc[np_idx],
                vc[np_idx], Bc[np_idx], lyc[np_idx], hyc[np_idx],
                idc[np_idx], vfc[np_idx], ufc[np_idx],
                ht_k, ht_v, v, top3=False, want_tags=False, is_canon=True, max_int0_pos=SE_INT0_POS, max_cstep=1
            )
            sc[np_idx] = u[s0 + np_idx] * np.maximum(0.0, v[bdst] - v[s0 + np_idx])
        se[s0:s1] = sc
    t_se = time.perf_counter() - t0

    t1 = time.perf_counter()
    uv_mass = u * v
    exp_cnt = min(N, int(target_N * exp_frac))
    exp_idx = np.argpartition(uv_mass, -exp_cnt)[-exp_cnt:] if exp_cnt < N else np.arange(N, dtype=np.int32)
    exp_idx = exp_idx[np.argsort(uv_mass[exp_idx])[::-1]]
    del uv_mass

    c_k = np.full(C_M, EMPTY_KEY, dtype=np.uint64)
    c_u = np.zeros(C_M, dtype=np.float32)
    c_cnt = 0
    MAX_CANDS = int(C_M * 0.65)

    for s0 in range(0, len(exp_idx), CHUNK):
        bi = exp_idx[s0:s0 + CHUNK]
        ui_b = u[bi]
        nz_u = ui_b > 0.0
        if not np.any(nz_u): continue
        bi = bi[nz_u]; ui_b = ui_b[nz_u]
        src, ec, st = step_batch_raw(states[bi])
        if len(src) == 0: continue
        u_n, A_n, lx_n, hx_n, v_n, B_n, ly_n, hy_n, id_n, vf_n, uf_n = st
        ib = (lx_n <= MAX_SIDE) & (ly_n <= MAX_SIDE) & ((lx_n.astype(np.int32) + ly_n.astype(np.int32)) <= MAX_L)
        ibi = np.flatnonzero(ib)
        if len(ibi) == 0: continue
        kib = pack_canon_vec(u_n[ibi], A_n[ibi], lx_n[ibi], hx_n[ibi], v_n[ibi], B_n[ibi], ly_n[ibi], hy_n[ibi], id_n[ibi], vf_n[ibi], uf_n[ibi])
        miss = (ht_lookup(ht_k, ht_v, kib) == NOT_FOUND)
        if not np.any(miss): continue
        ck = kib[miss]; im = ibi[miss]
        mass = (ui_b[src[im]] * w_lut[ec[im]]).astype(np.float32)

        order = np.argsort(ck)
        cks = ck[order]; ms = mass[order]
        first = np.empty(len(cks), dtype=np.bool_); first[0] = True
        first[1:] = (cks[1:] != cks[:-1])
        fidx = np.flatnonzero(first)
        uk = cks[fidx]; um = np.add.reduceat(ms, fidx)

        act = np.arange(len(uk), dtype=np.int32); qk = uk
        h = ((qk ^ (qk >> np.uint64(30))) * HASH_MUL) & C_MASK
        while len(act) > 0:
            tk = c_k[h]
            hit = (tk == qk)
            if np.any(hit): c_u[h[hit]] += um[act[hit]]
            emp = (tk == EMPTY_KEY)
            if np.any(emp) and c_cnt < MAX_CANDS:
                eh = h[emp]; c_k[eh] = qk[emp]
                won = (c_k[h] == qk) & emp
                if np.any(won):
                    c_u[h[won]] = um[act[won]]
                    c_cnt += int(np.count_nonzero(won))
                done = hit | won
            else:
                done = hit | emp
            cont = ~done
            act = act[cont]; qk = qk[cont]; h = (h[cont] + np.uint64(1)) & C_MASK

    del exp_idx
    occ = np.flatnonzero(c_k != EMPTY_KEY)
    cand_keys = c_k[occ]; cand_u = c_u[occ].astype(np.float64)
    del c_k, c_u, occ

    pre = min(len(cand_keys), int(target_N * pre_frac))
    if len(cand_keys) > pre:
        top_p = np.argpartition(cand_u, -pre)[-pre:]
        cand_keys = cand_keys[top_p]; cand_u = cand_u[top_p]
    t_exp = time.perf_counter() - t1

    t2 = time.perf_counter()
    M = len(cand_keys)
    cand_sc = np.empty(M, dtype=np.float64)
    cand_vinit = np.empty(M, dtype=np.float64)
    inv_rho = 1.0 / rho_cur
    for s0 in range(0, M, LA_CHUNK):
        s1 = min(M, s0 + LA_CHUNK)
        ck = cand_keys[s0:s1]
        uc, Ac, lxc, hxc, vc_arr, Bc, lyc, hyc, idc, vfc, ufc = unpack_keys_vec(ck)
        bdst = _resolve_coarsenings_core(
            uc, Ac, lxc, hxc, vc_arr, Bc, lyc, hyc, idc, vfc, ufc,
            ht_k, ht_v, v, top3=False, want_tags=False, is_canon=True, max_int0_pos=0, max_cstep=0
        )
        vc_val = v[bdst]
        src, ec, st = step_batch_raw(ck)
        if len(src) > 0:
            ch_v = _resolve_2op_v_batch(st, ht_k, ht_v, v)
            vest = np.bincount(src, weights=w_lut[ec] * ch_v, minlength=(s1 - s0)) * inv_rho
        else:
            vest = np.zeros(s1 - s0, dtype=np.float64)
        cand_vinit[s0:s1] = np.minimum(vc_val, vest)
        cand_sc[s0:s1] = cand_u[s0:s1] * np.maximum(0.0, vc_val - vest)
    del cand_u
    t_la = time.perf_counter() - t2

    # Unified top-target_N ranking across existing states AND lookahead candidates!
    all_sc = np.concatenate([se, np.minimum(cand_sc, 1e8)])
    take = min(len(all_sc), target_N)
    top_all = np.argpartition(all_sc, -take)[-take:] if take < len(all_sc) else np.arange(len(all_sc), dtype=np.int64)
    keep_idx = np.sort(top_all[top_all < N]).astype(np.int32)
    add_idx = top_all[top_all >= N] - N
    kept_frac = len(keep_idx) / max(1, take)
    del se, cand_sc, all_sc, top_all

    new_states = np.concatenate([states[keep_idx], cand_keys[add_idx]])
    warm_v = np.concatenate([v[keep_idx], cand_vinit[add_idx]])
    del cand_keys, cand_vinit, add_idx, keep_idx
    gc.collect()
    return new_states, warm_v, kept_frac, t_se, t_exp, t_la


# ---------------------------------------------------------------------------
# 9. Witnessed Zero-Float-Trust Exact int64 Collatz-Wielandt Certification
# ---------------------------------------------------------------------------
def _apply_witness_and_lookup(st, tags_c, ht_k, ht_v):
    """
    Independently apply the single proved monotone coarsening operation indicated
    by `tags_c` to freshly computed raw transitions `st`, asserting ALL monotone
    preconditions and verifying every destination exists in S (`ht_k`).
    ZERO floating-point operations!
    """
    u, A, lx, hx, v, B, ly, hy, idn, vf, uf = st
    m = len(lx)
    dst_v = np.full(m, NOT_FOUND, dtype=np.uint32)

    def _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf):
        assert np.all((tlx <= MAX_SIDE) & (tly <= MAX_SIDE) & ((tlx.astype(np.int32) + tly.astype(np.int32)) <= MAX_L))
        tk = pack_canon_vec(tu, tA, tlx, hx[idx], tv, tB, tly, hy[idx], idn[idx], tvf, tuf)
        lk = ht_lookup(ht_k, ht_v, tk)
        assert np.all(lk != NOT_FOUND), "Witnessed coarsening missed state set S!"
        dst_v[idx] = lk

    utags = np.unique(tags_c)
    for t in utags:
        ti = int(t)
        idx = np.flatnonzero(tags_c == t)
        tu = u[idx]; tA = A[idx]; tlx = lx[idx]
        tv = v[idx]; tB = B[idx]; tly = ly[idx]
        tvf = vf[idx]; tuf = uf[idx]

        if ti == TAG_CHAIN:
            dst_v[idx] = _resolve_chain_only(
                tu, tA, tlx, hx[idx], tv, tB, tly, hy[idx], idn[idx], tvf, tuf, ht_k, ht_v
            )
            continue

        c_steps = ti // 100
        sub = ti % 100
        assert 0 <= c_steps <= 2, f"Invalid prefix count in tag {ti}"
        for _ in range(c_steps):
            assert np.all((tlx.astype(np.int32) + tly.astype(np.int32)) > 0)
            tu, tA, tlx, tv, tB, tly = coarsen_one_vec(tu, tA, tlx, tv, tB, tly)

        if sub == TAG_EXACT:
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif sub == TAG_DF_U:
            assert np.all(tlx > 0)
            tu, tA, tlx = drop_front_vec(tu, tA, tlx)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif sub == TAG_DF_V:
            assert np.all(tly > 0)
            tv, tB, tly = drop_front_vec(tv, tB, tly)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif sub == TAG_DF_UV:
            assert np.all((tlx > 0) & (tly > 0))
            tu, tA, tlx = drop_front_vec(tu, tA, tlx)
            tv, tB, tly = drop_front_vec(tv, tB, tly)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif sub == TAG_DF_U2:
            assert np.all(tlx > 0)
            tu, tA, tlx = drop_front_vec(tu, tA, tlx)
            assert np.all(tlx > 0)
            tu, tA, tlx = drop_front_vec(tu, tA, tlx)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif sub == TAG_DF_V2:
            assert np.all(tly > 0)
            tv, tB, tly = drop_front_vec(tv, tB, tly)
            assert np.all(tly > 0)
            tv, tB, tly = drop_front_vec(tv, tB, tly)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif TAG_INT0_U <= sub < TAG_INT0_U + 12:
            pos = sub - TAG_INT0_U
            assert 1 <= pos <= 11 and np.all((tlx > pos) & (((tA >> np.uint16(pos)) & np.uint16(1)) == 0))
            tu, tA, tlx = del_pos_vec(tu, tA, tlx, pos)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        elif TAG_INT0_V <= sub < TAG_INT0_V + 12:
            pos = sub - TAG_INT0_V
            assert 1 <= pos <= 11 and np.all((tly > pos) & (((tB >> np.uint16(pos)) & np.uint16(1)) == 0))
            tv, tB, tly = del_pos_vec(tv, tB, tly, pos)
            _finish(idx, tu, tA, tlx, tv, tB, tly, tvf, tuf)
        else:
            raise AssertionError(f"Unknown witness tag {ti}")

    assert np.all(dst_v != NOT_FOUND)
    return dst_v


def exact_certify_witnessed(states, ht_k, ht_v, s_bounds, tags_c, v_float, y_num, p_num, q_den):
    t0 = time.perf_counter()
    # 1. Exact Python int positivity, tail contraction, and Jensen inequality
    assert p_num > 0 and q_den > 0 and DC > 0 and YD > 0 and y_num > YD
    assert min(CX) > 0 and min(CY) > 0
    assert CX[0] + 3 * CX[1] < DC and CX[2] + CX[3] + 2 * CX[4] < DC and 4 * CX[5] < DC
    assert CY[0] + 3 * CY[1] < DC and CY[2] + CY[3] + 2 * CY[4] < DC and 4 * CY[5] < DC
    lhs = pow(int(y_num), 16 * int(p_num))
    for r in range(5):
        exp = int(q_den) * int(PAT_FREQ[r])
        lhs *= pow(4 * int(CX[r]), exp)
        lhs *= pow(4 * int(CY[r]), exp)
    rhs = pow(int(YD), 16 * int(p_num)) * pow(int(DC), 32 * int(q_den))
    assert lhs >= rhs, f"Exact integer Jensen inequality FAILED for {p_num}/{q_den} at y={y_num}/{YD}!"

    # 1b. Verify initial state s_0 is in S, all states in S are distinct & bijectively indexed, and partition covers 0..N
    N = len(states)
    assert N > 0 and len(v_float) == N, "State/vector length mismatch!"
    assert len(s_bounds) == len(tags_c) + 1 and s_bounds[0] == 0 and s_bounds[-1] == N, "Incomplete chunk partition!"
    assert all(s_bounds[k] < s_bounds[k + 1] for k in range(len(tags_c))), "Non-strict chunk bounds!"
    init_k = pack_canon_vec(
        np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16), np.array([0], dtype=np.uint8),
        np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint16),
        np.array([0], dtype=np.uint8), np.array([24], dtype=np.uint8), np.array([0], dtype=np.uint8),
        np.array([0], dtype=np.uint8), np.array([0], dtype=np.uint8)
    )
    assert ht_lookup(ht_k, ht_v, init_k)[0] != NOT_FOUND, "Initial state s_0 missing from S!"
    assert np.array_equal(ht_lookup(ht_k, ht_v, states), np.arange(N, dtype=np.uint32)), "Duplicate or misindexed keys in S!"

    # 2. Exact int64 edge weights (D = DC * DC * YD = 5 * 10^9)
    D = int(DC) * int(DC) * int(YD)
    W_int = np.empty(48, dtype=np.int64)
    for px in range(6): W_int[px] = int(CX[px]) * int(DC) * int(YD)
    for py in range(6): W_int[6 + py] = int(CY[py]) * int(DC) * int(YD)
    for px in range(6):
        for py in range(6):
            W_int[12 + px * 6 + py] = int(CX[px]) * int(CY[py]) * int(y_num)

    max_w = int(W_int.max())
    V_SCALE = min(10**8, ((1 << 62) - 1) // (16 * max(max_w, D)))
    assert V_SCALE >= 10**6
    V = np.maximum(1, np.rint(v_float * (V_SCALE / float(v_float.max()))).astype(np.int64))
    assert int(V.min()) >= 1
    max_V = int(V.max())
    assert 12 * max_w * max_V < (1 << 62), "int64 LHS overflow guard failed"
    assert D * max_V < (1 << 62), "int64 RHS overflow guard failed"

    # 3. Independent from-scratch step_batch_raw + witness verification + exact int64 Collatz-Wielandt!
    N = len(states)
    D64 = np.int64(D)
    viols = 0
    max_slack = 0.0
    tot_edges = 0
    for k in range(len(tags_c)):
        s0, s1 = s_bounds[k], s_bounds[k + 1]
        src, ec, st = step_batch_raw(states[s0:s1])
        tk_ref = tags_c[k]
        assert len(src) == len(tk_ref), "Edge count mismatch vs witness!"
        order = np.argsort(src, kind='mergesort')
        tags_raw = np.empty(len(src), dtype=np.uint8)
        tags_raw[order] = tk_ref

        dst_v = _apply_witness_and_lookup(st, tags_raw, ht_k, ht_v)
        tot_edges += len(dst_v)
        terms = W_int[ec] * V[dst_v]
        src_s = src[order]; terms_s = terms[order]
        cnts = np.bincount(src_s, minlength=(s1 - s0))
        nz = np.flatnonzero(cnts > 0)
        row_sum = np.zeros(s1 - s0, dtype=np.int64)
        if len(nz) > 0:
            starts = np.zeros(s1 - s0, dtype=np.int64)
            starts[1:] = np.cumsum(cnts[:-1])
            row_sum[nz] = np.add.reduceat(terms_s, starts[nz])
        rhs_c = D64 * V[s0:s1]
        bad = row_sum > rhs_c
        if np.any(bad):
            viols += int(np.count_nonzero(bad))
        mr = float((row_sum / rhs_c).max())
        if mr > max_slack:
            max_slack = mr

    dt = time.perf_counter() - t0
    print(
        f"[cert] N={N:,} E={tot_edges:,} y={y_num}/{YD} D={D} V_max={max_V} "
        f"| viol={viols} max(AV/DV)={max_slack:.9f} in {dt:.2f}s",
        file=sys.stderr, flush=True
    )
    return viols, max_slack


def select_min_y_cert(p_num, q_den):
    rhs_j = pow(int(YD), 16 * int(p_num)) * pow(int(DC), 32 * int(q_den))
    prod_c = 1
    for r in range(5):
        exp = int(q_den) * int(PAT_FREQ[r])
        prod_c *= pow(4 * int(CX[r]), exp) * pow(4 * int(CY[r]), exp)
    lo, hi = YD + 1, 5 * YD
    while lo < hi:
        mid = (lo + hi) // 2
        if pow(mid, 16 * int(p_num)) * prod_c >= rhs_j:
            hi = mid
        else:
            lo = mid + 1
    return lo


def main():
    t_start = time.perf_counter()
    run_self_audits()

    y_cert = select_min_y_cert(P_NUM, Q_DEN)
    y_work = y_cert / YD
    w_lut = make_float_weights(y_work)
    print(f"[target] gamma_4 <= {P_NUM}/{Q_DEN} = {P_NUM/Q_DEN:.6f} | exact y_cert={y_cert}/{YD}={y_work:.6f}", file=sys.stderr, flush=True)

    # Step 1: Unbiased Plain-BFS seed (1.60M states) + analytical proxy v_0
    states = build_seed_bfs(K=12, DX=3, DY=3, HX=11, HY=11, cap_N=SEED_CAP_N)
    ht_k, ht_v = ht_build(states)
    v = init_v_proxy_vec(states)
    u = np.ones(len(states), dtype=np.float64)

    # Round 0: Zero-copy chunked Top-3 graph build at N=1.60M
    t0 = time.perf_counter()
    s_b, lptr_c, p0_c, p1_c, p2_c, ec_c, totE = build_csr_graph_top3_chunked(
        states, ht_k, ht_v, v, want_tags=False, max_int0_pos=RD0_INT0_POS
    )
    power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, len(states), w_lut, v, u, p_iters=10, u_iters=0)
    repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
    power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, len(states), w_lut, v, u, p_iters=10, u_iters=0)
    repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
    del p1_c, p2_c
    rho, rmin, rmax = power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, len(states), w_lut, v, u, p_iters=8, u_iters=9)
    del s_b, lptr_c, p0_c, ec_c
    gc.collect()
    print(f"[rd 0] N={len(states):,} E={totE:,} rho={rho:.6f} r=[{rmin:.6f},{rmax:.6f}] [{time.perf_counter()-t0:.1f}s]", file=sys.stderr, flush=True)

    # Step 2: Geometric 3-round lookahead schedule (1.60M -> 2.80M -> 3.80M -> 3.80M), full rebuild every round!
    n_rds = len(ROUND_SCHEDULE)
    sb_final = None
    tags_final = None
    for rd, (target_N, int0_pos, pre_f, exp_f) in enumerate(ROUND_SCHEDULE, start=1):
        tr0 = time.perf_counter()
        new_states, warm_v, kept_frac, t_se, t_exp, t_la = prune_and_regrow_lookahead(
            states, ht_k, ht_v, v, u, w_lut, rho, target_N, pre_f, exp_f
        )
        del states, ht_k, ht_v, v, u
        gc.collect()
        states = new_states; v = warm_v
        N = len(states)
        is_last = (rd == n_rds)
        ht_k, ht_v = ht_build(states)

        tg0 = time.perf_counter()
        s_b, lptr_c, p0_c, p1_c, p2_c, ec_c, totE = build_csr_graph_top3_chunked(
            states, ht_k, ht_v, v, want_tags=is_last, max_int0_pos=int0_pos
        )
        u = np.ones(1 if is_last else N, dtype=np.float64)
        if is_last:
            del ht_k, ht_v
            gc.collect()
            t_bg = time.perf_counter() - tg0
            tp0 = time.perf_counter()
            power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=12, u_iters=0, packed=True)
            repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
            power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=12, u_iters=0, packed=True)
            repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
            del p1_c, p2_c
            tags_final = [(p >> np.uint32(24)).astype(np.uint8) for p in p0_c]
            for k in range(len(p0_c)):
                p0_c[k] &= DST_MASK
            gc.collect()
            for rnd in range(4):
                rho, rmin, rmax = power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=16, u_iters=0)
                print(f"[polish {rnd}] y={y_cert}/{YD} rho={rho:.7f} r=[{rmin:.7f},{rmax:.7f}]", file=sys.stderr, flush=True)
                if rmax < 0.999985:
                    break
            t_pw = time.perf_counter() - tp0
            sb_final = s_b
            del lptr_c, p0_c, ec_c, u
            gc.collect()
        else:
            t_bg = time.perf_counter() - tg0
            tp0 = time.perf_counter()
            power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=10, u_iters=0, packed=False)
            repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
            power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=10, u_iters=0, packed=False)
            repick_top3_chunked_inplace(v, p0_c, p1_c, p2_c)
            del p1_c, p2_c
            rho, rmin, rmax = power_v_and_u_chunked(s_b, lptr_c, p0_c, ec_c, N, w_lut, v, u, p_iters=8, u_iters=9, packed=False)
            t_pw = time.perf_counter() - tp0
            del s_b, lptr_c, p0_c, ec_c
            gc.collect()

        print(
            f"[rd {rd}] N={N:,} E={totE:,} keep={100*kept_frac:.0f}% rho={rho:.6f} r=[{rmin:.6f},{rmax:.6f}] "
            f"(se={t_se:.1f}s exp={t_exp:.1f}s la={t_la:.1f}s bg={t_bg:.1f}s pw={t_pw:.1f}s tot={time.perf_counter()-tr0:.1f}s)",
            file=sys.stderr, flush=True
        )

    # Step 3: Rebuild state hash table & run independent zero-float-trust exact int64 certification!
    ht_k, ht_v = ht_build(states)
    viols, max_r = exact_certify_witnessed(states, ht_k, ht_v, sb_final, tags_final, v, y_cert, P_NUM, Q_DEN)
    assert viols == 0, f"Exact int64 certification failed with {viols} violations (max_r={max_r})!"

    print(f"[DONE] Certified gamma_4 <= {P_NUM}/{Q_DEN} = {P_NUM/Q_DEN:.6f} in {time.perf_counter()-t_start:.1f}s", file=sys.stderr, flush=True)
    print(json.dumps({"interval": ["1/4", f"{P_NUM}/{Q_DEN}"]}))


if __name__ == "__main__":
    main()
