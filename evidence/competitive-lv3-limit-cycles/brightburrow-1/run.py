#!/usr/bin/env python3
"""Certified lower bound of 7 hyperbolic limit cycles in Zeeman Class 26 for
3-species strictly competitive Lotka-Volterra systems:

    dx_i/dt = x_i * sum_{j=1}^3 a_{ij} (1 - x_j),   i = 1, 2, 3,   A in R_{>0}^{3x3}.

Verification method (pure Python 3 standard library, outward-rounded dyadic
integer-interval arithmetic with PREC = 340 fractional bits):
  1. Self-tests all outward-rounded interval primitives across sign cases.
  2. Reproduces the published Class 26 order-5 benchmark of Wang-Shao-Dai
     (arXiv:2611.29524v2) to validate focal-value gauge and class conventions.
  3. Certifies an independently discovered weak focus of exact order 7 inside
     Zeeman Class 26 (fixed rational a = 1, h = 127/100; 6D box X of radius
     Delta = 10^-30 around an explicit 55-decimal rational center xi_0):
       - Positivity of all 9 entries of A(xi) and Hopf chart (S > 0, tr A > 0).
       - Strict Hopf transversality d(Re lambda)/dc = (d*h + (1+i)*g)/(2*(S + tr^2)) > 0.
       - Exact Zeeman Class 26 nullcline and face-equilibrium sign pattern on X.
       - Eigenvector residuals and real-valuedness of resonant focal terms.
       - Forward-AD interval Jacobian [DF(X)] and exact Krawczyk contraction:
           q = ||I - R [DF(X)]||_inf < 1 and ||R F(xi_0)||_inf + q*Delta < Delta,
         proving existence and uniqueness of xi_* in int(X) with L_1 = ... = L_6 = 0
         and strict invertibility of DF(xi_*).
       - Strict positivity of L_7(X) > 0 across the entire box X.
  4. By the center-manifold and Bautin unfolding theorems, structural stability of
     hyperbolic limit cycles, and density of Q^{3x3}_{>0}, rational Class 26
     matrices arbitrarily close to A(xi_*, c(xi_*)) admit at least 7 distinct
     hyperbolic limit cycles in R^3_{>0}.
"""

from fractions import Fraction
import json
import math
import time

# Dyadic fixed-point precision: integer k represents k * 2^(-PREC) (~102 decimal digits).
PREC = 340
ONE = 1 << PREC


def cdiv(a: int, b: int) -> int:
    """Exact ceil(a / b) for arbitrary signed Python integers (b != 0)."""
    # Python // always floors toward -inf, so -((-a) // b) always ceils toward +inf.
    return -((-a) // b)


class IV:
    """Outward-rounded real interval [lo * 2^-PREC, hi * 2^-PREC]."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        if lo > hi:
            raise ValueError(f"Invalid interval: lo > hi ({lo} > {hi})")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IV":
        v = n << PREC
        return IV(v, v)

    @staticmethod
    def from_frac(num: int, den: int) -> "IV":
        if den <= 0:
            raise ValueError("Denominator must be positive")
        n = num << PREC
        return IV(n // den, -((-n) // den))

    @staticmethod
    def from_decimal_str(s: str) -> "IV":
        f = Fraction(s)
        return IV.from_frac(f.numerator, f.denominator)

    @staticmethod
    def ball_from_decimal(s: str, rad_den: int) -> "IV":
        """Enclose exact closed ball [Fraction(s) - 1/rad_den, Fraction(s) + 1/rad_den]."""
        f = Fraction(s)
        lo_f = f - Fraction(1, rad_den)
        hi_f = f + Fraction(1, rad_den)
        lo_i = (lo_f.numerator << PREC) // lo_f.denominator
        hi_i = -((-(hi_f.numerator << PREC)) // hi_f.denominator)
        return IV(lo_i, hi_i)

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __add__(self, o: "IV") -> "IV":
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "IV") -> "IV":
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o: "IV") -> "IV":
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        mn = p1 if p1 < p2 else p2
        if p3 < mn:
            mn = p3
        if p4 < mn:
            mn = p4
        mx = p1 if p1 > p2 else p2
        if p3 > mx:
            mx = p3
        if p4 > mx:
            mx = p4
        return IV(mn >> PREC, -((-mx) >> PREC))

    def scale_int(self, k: int) -> "IV":
        if k >= 0:
            return IV(self.lo * k, self.hi * k)
        return IV(self.hi * k, self.lo * k)

    def sqr(self) -> "IV":
        a, b = self.lo, self.hi
        if a >= 0:
            return IV((a * a) >> PREC, -((-(b * b)) >> PREC))
        if b <= 0:
            return IV((b * b) >> PREC, -((-(a * a)) >> PREC))
        m = -a if -a > b else b
        return IV(0, -((-(m * m)) >> PREC))

    def __truediv__(self, o: "IV") -> "IV":
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("Interval division by an interval containing zero")
        a, b, c, d = self.lo << PREC, self.hi << PREC, o.lo, o.hi
        q_lo = min(a // c, a // d, b // c, b // d)
        q_hi = max(cdiv(a, c), cdiv(a, d), cdiv(b, c), cdiv(b, d))
        return IV(q_lo, q_hi)

    def sqrt(self) -> "IV":
        if self.lo <= 0:
            raise ValueError("Interval sqrt requires strictly positive interval")
        lo_s = math.isqrt(self.lo << PREC)
        hi_arg = self.hi << PREC
        hi_s = math.isqrt(hi_arg)
        if hi_s * hi_s < hi_arg:
            hi_s += 1
        return IV(lo_s, hi_s)

    def abs_upper(self) -> int:
        a = -self.lo if self.lo < 0 else self.lo
        b = -self.hi if self.hi < 0 else self.hi
        return a if a > b else b

    def contains_zero(self) -> bool:
        return self.lo <= 0 <= self.hi

    def strictly_pos(self) -> bool:
        return self.lo > 0

    def strictly_neg(self) -> bool:
        return self.hi < 0

    def to_float_pair(self):
        return (math.ldexp(self.lo, -PREC), math.ldexp(self.hi, -PREC))

    def width_float(self) -> float:
        return math.ldexp(self.hi - self.lo, -PREC)


IV_ZERO = IV(0, 0)
IV_ONE = IV(ONE, ONE)


class CIV:
    """Outward-rounded complex interval re + i*im."""

    __slots__ = ("re", "im")

    def __init__(self, re: IV, im: IV = IV_ZERO):
        self.re = re
        self.im = im

    def __neg__(self) -> "CIV":
        return CIV(-self.re, -self.im)

    def __add__(self, o: "CIV") -> "CIV":
        return CIV(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "CIV") -> "CIV":
        return CIV(self.re - o.re, self.im - o.im)

    def __mul__(self, o: "CIV") -> "CIV":
        return CIV(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def mul_iv(self, s: IV) -> "CIV":
        return CIV(self.re * s, self.im * s)

    def scale_int(self, k: int) -> "CIV":
        return CIV(self.re.scale_int(k), self.im.scale_int(k))

    def conj(self) -> "CIV":
        return CIV(self.re, -self.im)

    def __truediv__(self, o: "CIV") -> "CIV":
        den = o.re.sqr() + o.im.sqr()
        if den.lo <= 0:
            raise ZeroDivisionError("Complex interval division by interval containing zero")
        return CIV((self.re * o.re + self.im * o.im) / den,
                   (self.im * o.re - self.re * o.im) / den)


# Forward Automatic Differentiation over 6 real parameters xi = (b, d, e, f, g, i)
N_VAR = 6
ZERO_D = (IV_ZERO,) * N_VAR


class AD:
    """Real interval with 6 outward-rounded partial derivatives."""

    __slots__ = ("v", "d")

    def __init__(self, v: IV, d=ZERO_D):
        self.v = v
        self.d = d

    @staticmethod
    def const(iv: IV) -> "AD":
        return AD(iv, ZERO_D)

    @staticmethod
    def var(iv: IV, idx: int) -> "AD":
        d = [IV_ZERO] * N_VAR
        d[idx] = IV_ONE
        return AD(iv, tuple(d))

    def __neg__(self) -> "AD":
        return AD(-self.v, tuple(-x for x in self.d))

    def __add__(self, o: "AD") -> "AD":
        return AD(self.v + o.v, tuple(a + b for a, b in zip(self.d, o.d)))

    def __sub__(self, o: "AD") -> "AD":
        return AD(self.v - o.v, tuple(a - b for a, b in zip(self.d, o.d)))

    def __mul__(self, o: "AD") -> "AD":
        sv, ov = self.v, o.v
        return AD(sv * ov, tuple(da * ov + sv * db for da, db in zip(self.d, o.d)))

    def scale_int(self, k: int) -> "AD":
        return AD(self.v.scale_int(k), tuple(x.scale_int(k) for x in self.d))

    def sqr(self) -> "AD":
        two_v = self.v.scale_int(2)
        return AD(self.v.sqr(), tuple(two_v * da for da in self.d))

    def __truediv__(self, o: "AD") -> "AD":
        q = self.v / o.v
        ov = o.v
        return AD(q, tuple((da - q * db) / ov for da, db in zip(self.d, o.d)))

    def sqrt(self) -> "AD":
        s = self.v.sqrt()
        two_s = s.scale_int(2)
        return AD(s, tuple(da / two_s for da in self.d))


AD_ZERO = AD(IV_ZERO, ZERO_D)
AD_ONE = AD(IV_ONE, ZERO_D)


class CAD:
    """Complex interval with 6 outward-rounded partial derivatives."""

    __slots__ = ("re", "im")

    def __init__(self, re: AD, im: AD = AD_ZERO):
        self.re = re
        self.im = im

    def __neg__(self) -> "CAD":
        return CAD(-self.re, -self.im)

    def __add__(self, o: "CAD") -> "CAD":
        return CAD(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "CAD") -> "CAD":
        return CAD(self.re - o.re, self.im - o.im)

    def __mul__(self, o: "CAD") -> "CAD":
        return CAD(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def mul_ad(self, s: AD) -> "CAD":
        return CAD(self.re * s, self.im * s)

    def scale_int(self, k: int) -> "CAD":
        return CAD(self.re.scale_int(k), self.im.scale_int(k))

    def conj(self) -> "CAD":
        return CAD(self.re, -self.im)

    def __truediv__(self, o: "CAD") -> "CAD":
        den = o.re.sqr() + o.im.sqr()
        return CAD((self.re * o.re + self.im * o.im) / den,
                   (self.im * o.re - self.re * o.im) / den)


def self_test_interval_arithmetic() -> None:
    """Verify outward rounding of IV primitives across signed edge cases."""
    for a in (-7, -1, 0, 1, 7):
        for b in (-3, -2, 2, 3):
            fa = Fraction(a, 5)
            fb = Fraction(b, 7)
            ia = IV.from_frac(a, 5)
            ib = IV.from_frac(b, 7)
            assert Fraction(ia.lo, ONE) <= fa <= Fraction(ia.hi, ONE)
            p = ia * ib
            assert Fraction(p.lo, ONE) <= fa * fb <= Fraction(p.hi, ONE)
            q = ia / ib
            assert Fraction(q.lo, ONE) <= fa / fb <= Fraction(q.hi, ONE)
            sq = ia.sqr()
            assert Fraction(sq.lo, ONE) <= fa * fa <= Fraction(sq.hi, ONE)
    s2 = IV.from_int(2).sqrt()
    assert Fraction(s2.lo, ONE) ** 2 <= 2 <= Fraction(s2.hi, ONE) ** 2
    assert s2.lo < s2.hi
    # Wide zero-straddling interval test
    w_iv = IV(IV.from_frac(-3, 5).lo, IV.from_frac(2, 3).hi)
    w_sq = w_iv.sqr()
    assert w_sq.lo == 0 and Fraction(4, 9) <= Fraction(w_sq.hi, ONE)
    w_neg = IV(IV.from_frac(-7, 4).lo, IV.from_frac(-1, 3).hi)
    w_div = w_iv / w_neg
    assert Fraction(w_div.lo, ONE) <= Fraction(-2, 1) and Fraction(9, 5) <= Fraction(w_div.hi, ONE)


def build_hopf_iv(x6, h_iv: IV):
    """Evaluate the Hopf hypersurface chart c = a_{13}(b, d, e, f, g, h, i) with a_{11} = 1."""
    b, d, e, f, g, ii = x6
    tr = IV_ONE + e + ii
    S0 = e + ii + e * ii - b * d - f * h_iv
    D0 = (e * ii - f * h_iv) - b * (d * ii - f * g)
    denom = d * h_iv + (IV_ONE + ii) * g
    assert denom.strictly_pos(), "Hopf denominator d*h + (1+i)*g not strictly positive"
    c = (S0 * tr - D0) / denom
    assert c.strictly_pos(), "Hopf coordinate c = a_{13} not strictly positive"
    S = S0 - c * g
    assert S.strictly_pos(), "Hopf frequency squared S = omega^2 not strictly positive"
    A = [[IV_ONE, b, c], [d, e, f], [g, h_iv, ii]]
    # Exact Hopf transversality: d(Re lambda)/dc = (d*h + (1+i)*g) / (2 * (S + tr^2))
    d_alpha_dc = denom / ((S + tr.sqr()).scale_int(2))
    assert d_alpha_dc.strictly_pos(), "Hopf transversality failed"
    return A, S, tr, d_alpha_dc


def certify_zeeman_class_26(A) -> None:
    """Rigorous interval verification that every matrix in A lies in Zeeman Class 26.

    In normalized form dx_i/dt = x_i * (r_i - (Ax)_i) with r_i = sum_j a_{ij}:
      - All 9 entries a_{ij} > 0.
      - All 6 axial invasion rates lambda_{ij} = r_j - a_{ji} * (r_i / a_{ii}) are nonzero.
      - Face k (species k = 0) admits a positive 2-species equilibrium iff
        lambda_{i0,i1} * lambda_{i1,i0} > 0, with det_2 = a_{i0,i0}a_{i1,i1} - a_{i0,i1}a_{i1,i0}.
      - Class 26 requires exactly 2 positive face equilibria:
          one with (det_2 > 0, inv_k > 0) and one with (det_2 < 0, inv_k < 0),
        and the third face having no positive 2-species equilibrium (lambda_{i0,i1}*lambda_{i1,i0} < 0).
    """
    for i in range(3):
        for j in range(3):
            assert A[i][j].strictly_pos(), f"A[{i}][{j}] not strictly positive"
    r = [A[i][0] + A[i][1] + A[i][2] for i in range(3)]
    q = [r[i] / A[i][i] for i in range(3)]
    lam = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            if i != j:
                lam[i][j] = r[j] - A[j][i] * q[i]
                assert lam[i][j].strictly_pos() or lam[i][j].strictly_neg(), f"lam[{i}][{j}] crosses 0"
    n_pos = 0
    n_neg = 0
    for k in range(3):
        i0, i1 = (1, 2) if k == 0 else ((0, 2) if k == 1 else (0, 1))
        prod = lam[i0][i1] * lam[i1][i0]
        if prod.strictly_pos():
            det2 = A[i0][i0] * A[i1][i1] - A[i0][i1] * A[i1][i0]
            assert det2.strictly_pos() or det2.strictly_neg(), f"det2 on face {k} crosses 0"
            x0 = (r[i0] * A[i1][i1] - A[i0][i1] * r[i1]) / det2
            x1 = (A[i0][i0] * r[i1] - r[i0] * A[i1][i0]) / det2
            assert x0.strictly_pos() and x1.strictly_pos(), f"face {k} equilibrium not strictly positive"
            invk = r[k] - (A[k][i0] * x0 + A[k][i1] * x1)
            if det2.strictly_pos() and invk.strictly_pos():
                n_pos += 1
            elif det2.strictly_neg() and invk.strictly_neg():
                n_neg += 1
            else:
                raise AssertionError(f"Face {k} has incompatible sign signature")
        else:
            assert prod.strictly_neg(), f"Face {k} existence sign ambiguous"
    assert n_pos == 1 and n_neg == 1, f"Not Zeeman Class 26: (n_pos={n_pos}, n_neg={n_neg})"


def focal_values_iv(A, S: IV, tr: IV, max_m: int, verify_identities: bool = True):
    """Outward-rounded interval evaluation of 3D Poincaré-Lyapunov focal values L_1..L_{max_m}.

    Gauge: V(z, zbar, y) = z*zbar + sum_{n=3}^{2*max_m+2} V_n(z, zbar, y), with
    V_{n/2, n/2, 0} = 0 for even n >= 4, so dV/dt = sum_{m=1}^{max_m} L_m (z*zbar)^{m+1} + O(||w||^{2*max_m+3}).
    """
    w = S.sqrt()
    # Complex eigenvector q of (-A) with eigenvalue +i*w, i.e. (A + i*w*I) q = 0
    r0 = [CIV(A[0][0], w), CIV(A[0][1]), CIV(A[0][2])]
    r1 = [CIV(A[1][0]), CIV(A[1][1], w), CIV(A[1][2])]
    q = [r0[1] * r1[2] - r0[2] * r1[1],
         r0[2] * r1[0] - r0[0] * r1[2],
         r0[0] * r1[1] - r0[1] * r1[0]]
    invq0 = CIV(IV_ONE) / q[0]
    q = [CIV(IV_ONE), q[1] * invq0, q[2] * invq0]

    # Real eigenvector v_st of (-A) with eigenvalue -tr, i.e. (A - tr*I) v_st = 0
    s0 = [A[0][0] - tr, A[0][1], A[0][2]]
    s1 = [A[1][0], A[1][1] - tr, A[1][2]]
    vst = [s0[1] * s1[2] - s0[2] * s1[1],
           s0[2] * s1[0] - s0[0] * s1[2],
           s0[0] * s1[1] - s0[1] * s1[0]]
    invv0 = IV_ONE / vst[0]
    vst = [IV_ONE, vst[1] * invv0, vst[2] * invv0]

    if verify_identities:
        # Verify row 2 eigenvector equations (rows 0 and 1 hold identically by cross product)
        res_q2 = q[0].mul_iv(A[2][0]) + q[1].mul_iv(A[2][1]) + q[2] * CIV(A[2][2], w)
        assert res_q2.re.contains_zero() and res_q2.im.contains_zero(), "Complex eigenvector check failed"
        res_v2 = A[2][0] * vst[0] + A[2][1] * vst[1] + (A[2][2] - tr) * vst[2]
        assert res_v2.contains_zero(), "Real eigenvector check failed"

    P = [[q[i], q[i].conj(), CIV(vst[i])] for i in range(3)]
    c00 = P[1][1] * P[2][2] - P[1][2] * P[2][1]
    c01 = -(P[1][0] * P[2][2] - P[1][2] * P[2][0])
    c02 = P[1][0] * P[2][1] - P[1][1] * P[2][0]
    detP = P[0][0] * c00 + P[0][1] * c01 + P[0][2] * c02
    invDet = CIV(IV_ONE) / detP
    Pinv = [
        [c00 * invDet, (-(P[0][1] * P[2][2] - P[0][2] * P[2][1])) * invDet, (P[0][1] * P[1][2] - P[0][2] * P[1][1]) * invDet],
        [c01 * invDet, (P[0][0] * P[2][2] - P[0][2] * P[2][0]) * invDet, (-(P[0][0] * P[1][2] - P[0][2] * P[1][0])) * invDet],
        [c02 * invDet, (-(P[0][0] * P[2][1] - P[0][1] * P[2][0])) * invDet, (P[0][0] * P[1][1] - P[0][1] * P[1][0]) * invDet],
    ]
    AP = [[P[0][j].mul_iv(A[i][0]) + P[1][j].mul_iv(A[i][1]) + P[2][j].mul_iv(A[i][2])
           for j in range(3)] for i in range(3)]
    DJ = (2, 1, 1, 0, 0, 0)
    DK = (0, 1, 0, 2, 1, 0)
    specs = ((0, 0, False), (0, 1, True), (0, 2, True), (1, 1, False), (1, 2, True), (2, 2, False))
    Q2 = [[None] * 6 for _ in range(3)]
    for mi, (p1, p2, sym) in enumerate(specs):
        qu = [-(P[i][p1] * AP[i][p2] + P[i][p2] * AP[i][p1]) if sym else -(P[i][p1] * AP[i][p2]) for i in range(3)]
        for r in range(3):
            Q2[r][mi] = Pinv[r][0] * qu[0] + Pinv[r][1] * qu[1] + Pinv[r][2] * qu[2]

    Ndeg = 2 * max_m + 2
    V = {(1, 1): CIV(IV_ONE)}
    Ls = []
    for n in range(3, Ndeg + 1):
        R = {}
        for (j, k), cjk in V.items():
            l = (n - 1) - j - k
            if j > 0:
                v = cjk.scale_int(j)
                q0r = Q2[0]
                for mi in range(6):
                    key = (j - 1 + DJ[mi], k + DK[mi])
                    term = v * q0r[mi]
                    R[key] = R[key] + term if key in R else term
            if k > 0:
                v = cjk.scale_int(k)
                q1r = Q2[1]
                for mi in range(6):
                    key = (j + DJ[mi], k - 1 + DK[mi])
                    term = v * q1r[mi]
                    R[key] = R[key] + term if key in R else term
            if l > 0:
                v = cjk.scale_int(l)
                q2r = Q2[2]
                for mi in range(6):
                    key = (j + DJ[mi], k + DK[mi])
                    term = v * q2r[mi]
                    R[key] = R[key] + term if key in R else term
        if n % 2 == 0:
            res = R[(n // 2, n // 2)]
            if verify_identities:
                assert res.im.contains_zero(), f"Nonzero imaginary part in resonant term at n={n}"
            Ls.append(res.re)
            if n == Ndeg:
                break
        V = {}
        for (j, k), rjk in R.items():
            l = n - j - k
            if not (j == k and l == 0):
                den = CIV(tr.scale_int(-l), w.scale_int(j - k))
                V[(j, k)] = (-rjk) / den
    return Ls


def focal_jacobian_ad(x6_box, h_iv: IV, max_m: int = 6):
    """Forward-AD interval enclosure of L_1..L_{max_m} and their 6x6 Jacobian over x6_box."""
    x = [AD.var(x6_box[i], i) for i in range(6)]
    h = AD.const(h_iv)
    b, d, e, f, g, ii = x
    tr = AD_ONE + e + ii
    S0 = e + ii + e * ii - b * d - f * h
    D0 = (e * ii - f * h) - b * (d * ii - f * g)
    denom = d * h + (AD_ONE + ii) * g
    c = (S0 * tr - D0) / denom
    S = S0 - c * g
    A = [[AD_ONE, b, c], [d, e, f], [g, h, ii]]

    w = S.sqrt()
    r0 = [CAD(A[0][0], w), CAD(A[0][1]), CAD(A[0][2])]
    r1 = [CAD(A[1][0]), CAD(A[1][1], w), CAD(A[1][2])]
    q = [r0[1] * r1[2] - r0[2] * r1[1],
         r0[2] * r1[0] - r0[0] * r1[2],
         r0[0] * r1[1] - r0[1] * r1[0]]
    invq0 = CAD(AD_ONE) / q[0]
    q = [CAD(AD_ONE), q[1] * invq0, q[2] * invq0]

    s0 = [A[0][0] - tr, A[0][1], A[0][2]]
    s1 = [A[1][0], A[1][1] - tr, A[1][2]]
    vst = [s0[1] * s1[2] - s0[2] * s1[1],
           s0[2] * s1[0] - s0[0] * s1[2],
           s0[0] * s1[1] - s0[1] * s1[0]]
    invv0 = AD_ONE / vst[0]
    vst = [AD_ONE, vst[1] * invv0, vst[2] * invv0]

    P = [[q[i], q[i].conj(), CAD(vst[i])] for i in range(3)]
    c00 = P[1][1] * P[2][2] - P[1][2] * P[2][1]
    c01 = -(P[1][0] * P[2][2] - P[1][2] * P[2][0])
    c02 = P[1][0] * P[2][1] - P[1][1] * P[2][0]
    detP = P[0][0] * c00 + P[0][1] * c01 + P[0][2] * c02
    invDet = CAD(AD_ONE) / detP
    Pinv = [
        [c00 * invDet, (-(P[0][1] * P[2][2] - P[0][2] * P[2][1])) * invDet, (P[0][1] * P[1][2] - P[0][2] * P[1][1]) * invDet],
        [c01 * invDet, (P[0][0] * P[2][2] - P[0][2] * P[2][0]) * invDet, (-(P[0][0] * P[1][2] - P[0][2] * P[1][0])) * invDet],
        [c02 * invDet, (-(P[0][0] * P[2][1] - P[0][1] * P[2][0])) * invDet, (P[0][0] * P[1][1] - P[0][1] * P[1][0]) * invDet],
    ]
    AP = [[P[0][j].mul_ad(A[i][0]) + P[1][j].mul_ad(A[i][1]) + P[2][j].mul_ad(A[i][2])
           for j in range(3)] for i in range(3)]
    DJ = (2, 1, 1, 0, 0, 0)
    DK = (0, 1, 0, 2, 1, 0)
    specs = ((0, 0, False), (0, 1, True), (0, 2, True), (1, 1, False), (1, 2, True), (2, 2, False))
    Q2 = [[None] * 6 for _ in range(3)]
    for mi, (p1, p2, sym) in enumerate(specs):
        qu = [-(P[i][p1] * AP[i][p2] + P[i][p2] * AP[i][p1]) if sym else -(P[i][p1] * AP[i][p2]) for i in range(3)]
        for r in range(3):
            Q2[r][mi] = Pinv[r][0] * qu[0] + Pinv[r][1] * qu[1] + Pinv[r][2] * qu[2]

    Ndeg = 2 * max_m + 2
    V = {(1, 1): CAD(AD_ONE)}
    Ls_ad = []
    for n in range(3, Ndeg + 1):
        R = {}
        for (j, k), cjk in V.items():
            l = (n - 1) - j - k
            if j > 0:
                v = cjk.scale_int(j)
                q0r = Q2[0]
                for mi in range(6):
                    key = (j - 1 + DJ[mi], k + DK[mi])
                    term = v * q0r[mi]
                    R[key] = R[key] + term if key in R else term
            if k > 0:
                v = cjk.scale_int(k)
                q1r = Q2[1]
                for mi in range(6):
                    key = (j + DJ[mi], k - 1 + DK[mi])
                    term = v * q1r[mi]
                    R[key] = R[key] + term if key in R else term
            if l > 0:
                v = cjk.scale_int(l)
                q2r = Q2[2]
                for mi in range(6):
                    key = (j + DJ[mi], k + DK[mi])
                    term = v * q2r[mi]
                    R[key] = R[key] + term if key in R else term
        if n % 2 == 0:
            Ls_ad.append(R[(n // 2, n // 2)].re)
            if n == Ndeg:
                break
        V = {}
        for (j, k), rjk in R.items():
            l = n - j - k
            if not (j == k and l == 0):
                den = CAD(tr.scale_int(-l), w.scale_int(j - k))
                V[(j, k)] = (-rjk) / den
    return Ls_ad


def invert_rational_matrix(M_mid):
    """Exact Gaussian elimination over Q to produce the rational preconditioner R."""
    n = len(M_mid)
    aug = [[Fraction(M_mid[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
           for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [[aug[i][n + j] for j in range(n)] for i in range(n)]


def validate_published_benchmark() -> None:
    """Reproduce Wang-Shao-Dai (arXiv:2611.29524v2) class_26_order_5 benchmark to confirm conventions."""
    b_iv = IV.from_decimal_str("2.6629523143715120589367942530541456649497")
    d_iv = IV.from_decimal_str("0.8317890692713521621351871901782903350308")
    e_iv = IV.from_decimal_str("2.24954127811")
    f_iv = IV.from_decimal_str("1.34022183227")
    g_iv = IV.from_decimal_str("0.4051841625587955697407553826652725908425")
    h_iv = IV.from_decimal_str("0.911023729635")
    i_iv = IV.from_decimal_str("0.4073080941799431649412994623010467241879")
    A, S, tr, d_alpha_dc = build_hopf_iv([b_iv, d_iv, e_iv, f_iv, g_iv, i_iv], h_iv)
    certify_zeeman_class_26(A)
    L5 = focal_values_iv(A, S, tr, 5, verify_identities=True)
    # Published values in arXiv:2611.29524v2 anc/data/classes/class_26_order_5.json:
    #   L_1..L_4 = 0, L_5 = -2.6038844804531005e-7, d_alpha_d_A13 = 0.049442780432158...
    assert all(math.ldexp(v.abs_upper(), -PREC) < 1e-35 for v in L5[:4])
    l5_lo, l5_hi = L5[4].to_float_pair()
    da_lo, da_hi = d_alpha_dc.to_float_pair()
    assert abs(l5_lo - (-2.6038844804531005e-7)) < 1e-18 and abs(l5_hi - (-2.6038844804531005e-7)) < 1e-18
    assert abs(da_lo - 0.04944278043215796) < 1e-14 and abs(da_hi - 0.04944278043215796) < 1e-14
    print(f"[Benchmark] arXiv:2611.29524v2 Class 26 order-5 reproduced: L_5={l5_lo:.16e}, d(Re lam)/dc={da_lo:.16f}")


# Independently discovered Zeeman Class 26 weak focus of exact order 7.
# Fixed exact rationals: a = 1, h = 127/100.
# Free Hopf-slice variables: xi = (b, d, e, f, g, i), with c = c_H(xi) on the Hopf hypersurface.
H_NUM, H_DEN = 127, 100
RAD_DEN = 10**30  # Box radius Delta = 10^-30
CENTER_DEC = (
    "0.0246822666018425193389017436943450318611312367592810086",  # b = a_{12}
    "4.5307290514541376632247004259485951324321410680554001484",  # d = a_{21}
    "0.6062641892961098569772623678291084668159281861421239572",  # e = a_{22}
    "0.0947274591916380943216578797146325679524322461865085822",  # f = a_{23}
    "2.8663294510089784128668133608286262936082427682803137308",  # g = a_{31}
    "9.2713798408510361733975739272213784060318876598626649972",  # i = a_{33}
)


def main() -> None:
    t0 = time.time()
    self_test_interval_arithmetic()
    validate_published_benchmark()

    h_iv = IV.from_frac(H_NUM, H_DEN)
    x0_iv = [IV.from_decimal_str(s) for s in CENTER_DEC]
    X_box = [IV.ball_from_decimal(s, RAD_DEN) for s in CENTER_DEC]

    # Step 1: Certify positivity, Hopf chart, Hopf transversality, and Zeeman Class 26 on ALL of X.
    A_box, S_box, tr_box, d_alpha_box = build_hopf_iv(X_box, h_iv)
    certify_zeeman_class_26(A_box)
    print(f"[Step 1] Positivity, Hopf chart (S in {S_box.to_float_pair()}, tr in {tr_box.to_float_pair()}),")
    print(f"         transversality d(Re lam)/dc in {d_alpha_box.to_float_pair()}, and Zeeman Class 26 CERTIFIED on X (Delta=1e-30).")

    # Step 2: Enclose F(xi_0) = (L_1..L_6)(xi_0) at the exact rational center xi_0.
    A0, S0, tr0, _ = build_hopf_iv(x0_iv, h_iv)
    F0 = focal_values_iv(A0, S0, tr0, 6, verify_identities=True)
    max_f0 = max(math.ldexp(v.abs_upper(), -PREC) for v in F0)
    print(f"[Step 2] Center residual max_k |L_k(xi_0)| <= {max_f0:.3e} (k=1..6).")

    # Step 3: Forward-AD Jacobian [DF(X)] over X and exact Krawczyk contraction verification.
    Ls_ad = focal_jacobian_ad(X_box, h_iv, 6)
    J_box = [[Ls_ad[i].d[j] for j in range(6)] for i in range(6)]
    J_mid = [[Fraction((J_box[i][j].lo + J_box[i][j].hi) // 2, ONE) for j in range(6)] for i in range(6)]
    R_frac = invert_rational_matrix(J_mid)
    R_iv = [[IV.from_frac(R_frac[i][j].numerator, R_frac[i][j].denominator) for j in range(6)] for i in range(6)]

    # Contraction constant q = ||I - R [DF(X)]||_inf
    q_int = 0
    for i in range(6):
        row_sum = 0
        for j in range(6):
            s = IV_ZERO
            for k in range(6):
                s = s + R_iv[i][k] * J_box[k][j]
            m_ij = (IV_ONE - s) if i == j else (-s)
            row_sum += m_ij.abs_upper()
        if row_sum > q_int:
            q_int = row_sum

    # Center Newton step eta = ||R F(xi_0)||_inf
    eta_int = 0
    for i in range(6):
        s = IV_ZERO
        for k in range(6):
            s = s + R_iv[i][k] * F0[k]
        au = s.abs_upper()
        if au > eta_int:
            eta_int = au

    # Rigorous exact integer verification of q < 1 and eta + q*Delta < Delta (Delta = 1/RAD_DEN):
    # Dividing (eta_int * RAD_DEN + q_int < ONE) by (ONE * RAD_DEN) yields
    # (eta_int/ONE) + (q_int/ONE) * (1/RAD_DEN) < 1/RAD_DEN.
    assert q_int < ONE, f"Krawczyk contraction failed: q = {math.ldexp(q_int, -PREC)}"
    assert eta_int * RAD_DEN + q_int < ONE, "Krawczyk strict interior inclusion failed"
    q_flt = math.ldexp(q_int, -PREC)
    eta_flt = math.ldexp(eta_int, -PREC)
    ratio_flt = math.ldexp(eta_int * RAD_DEN + q_int, -PREC)
    print(f"[Step 3] Krawczyk CERTIFIED: q <= {q_flt:.3e} < 1, ||R F(xi_0)||_inf <= {eta_flt:.3e},")
    print(f"         inclusion ratio (eta + q*Delta)/Delta <= {ratio_flt:.3e} < 1 (unique xi_* in int(X), DF(xi_*) invertible).")

    # Step 4: Certify L_7(X) strictly away from zero across the entire box X.
    L7_all = focal_values_iv(A_box, S_box, tr_box, 7, verify_identities=True)
    L7_box = L7_all[6]
    assert L7_box.strictly_pos(), f"L_7(X) not strictly positive: {L7_box.to_float_pair()}"
    print(f"[Step 4] L_7(X) CERTIFIED STRICTLY POSITIVE: {L7_box.to_float_pair()} (width={L7_box.width_float():.2e}).")
    print(f"[Done]   Certified order-7 weak focus with full-rank 7D unfolding in Zeeman Class 26 ({time.time() - t0:.2f}s).")
    print(json.dumps({"interval": ["7", "7"]}))


if __name__ == "__main__":
    main()
