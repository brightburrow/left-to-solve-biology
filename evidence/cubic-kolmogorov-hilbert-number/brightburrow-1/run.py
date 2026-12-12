#!/usr/bin/env python3
"""Certified lower bound H_K(4) >= 16: at least 16 distinct hyperbolic limit cycles
in the open first quadrant {x > 0, y > 0} for planar quartic Kolmogorov systems

    dx/dt = x * p(x, y),    dy/dt = y * q(x, y),    deg(p), deg(q) <= 3,

with explicit rational polynomials p, q in Q[x, y].

Record context (cubic-kolmogorov-hilbert-number):
  - Published record for degree 4: H_K(4) >= 13 (Carvalho-da Cruz-Gouveia 2023;
    Gasull-Santana 2025).
  - This certificate establishes H_K(4) >= 16 via an independently discovered
    asymmetric simultaneous bi-focus of exact orders (8, 8) at two distinct positive
    equilibria E_1 = (1, 1) and E_2 = (x_2*, 2) in {x > 0, y > 0}, with a certified
    full-rank 16-parameter Bautin unfolding.

Verification method (100% pure Python 3 standard library, outward-rounded dyadic
fixed-point integer-interval arithmetic with PREC = 400 fractional bits ~ 120 dps):
  1. Self-tests all outward-rounded interval and Forward-AD primitives across sign
     and quadrant combinations.
  2. Validates the planar quartic Kolmogorov focal-value recursion on two exact
     analytic benchmarks: the classical Lotka-Volterra center (L_1 = ... = L_8 = 0)
     and the quartic perturbation P = (1 - y) + (x - 1)^3, Q = x - 1 (exact L_1 = 3/4).
  3. Parameterizes the exact Bi-Hopf manifold H_{1,2}^{(4)} with fixed exact
     p_6 = 1 and y_2 = 2 by 14 real parameters
       z = (x_2, p_3, p_4, p_5, p_7, p_8, p_9, q_3, q_4, q_5, q_6, q_7, q_8, q_9),
     where the 6 linear equilibrium and zero-trace conditions at E_1 = (1, 1) and
     E_2 = (x_2, 2) solve in closed rational form for (p_0, p_1, p_2, q_0, q_1, q_2).
  4. On the 14D closed box B = z_0 + [-Delta, Delta]^14 (Delta = 10^-40) around an
     explicit 70-decimal rational center z_0, certifies using outward-rounded
     interval enclosures X >= B:
       - Strict positivity and disjointness of E_1 = (1, 1), E_2 = (x_2, 2) in R_{>0}^2,
         plus strict trace-block determinant det d(alpha_1, alpha_2)/d(dp_1, dq_2)
         = (2 - x_2) / 4 > 0.37 > 0.
       - Direct polynomial substitution check of P(E_k) = Q(E_k) = tr J(E_k) = 0,
         shifted Taylor expansion identities, and exact linear canonicalization
         T_k J(E_k) T_k^{-1} = [[0, -w_k], [w_k, 0]] with w_k^2 = det J(E_k) > 7.6 > 0.
       - Real-valuedness of all 16 resonant Lyapunov terms Im(R_{2m+2}[m+1]) ~ 0.
       - Forward-AD interval Jacobian [DF(X)] in IR^{14x14} and exact integer-verified
         Krawczyk contraction with explicit dyadic rational preconditioner R:
           q = ||I - R [DF(X)]||_inf < 1   and   ||R F(z_0)||_inf + q*Delta < Delta,
         proving existence and uniqueness of z_* in int(B) with
           L_1^(1) = ... = L_7^(1) = 0,   L_1^(2) = ... = L_7^(2) = 0,
         and strict invertibility of DF(z_*).
       - Strict nonvanishing of BOTH 8th focal values on all of X:
           L_8^(1)(X) > 0   and   L_8^(2)(X) < 0.
  5. By the block-lower-triangular 16x16 Bautin Jacobian in (dp_1, dq_2, z),
     simultaneous Bautin unfolding in disjoint disks U_1, U_2 subset {x > 0, y > 0},
     persistence of hyperbolic limit cycles, and density of Q[x, y], rational quartic
     Kolmogorov systems exist with at least 8 + 8 = 16 distinct hyperbolic limit
     cycles in the open first quadrant.
"""

from fractions import Fraction
import json
import math
import time

# Dyadic fixed-point precision: integer k represents k * 2^(-PREC) (~120.4 decimal digits).
PREC = 400
ONE = 1 << PREC

# 14D parameter space: z = (x2, p3, p4, p5, p7, p8, p9, q3, q4, q5, q6, q7, q8, q9)
# with exact integer constants y2 = 2 and p6 = 1.
N_VAR = 14
DELTA_EXP = 40
DELTA_DEN = 10 ** DELTA_EXP

# Explicit 70-decimal rational center z_0 (polished offline to 165 digits).
Z0_STRS = [
    "0.5172134039656154263732449833145514954656105099027650410812988411813608",
    "-1.166454823485683143510074849997588217006478396315142378624536230279021",
    "0.3375523919174728849633942884799635613837721454407719331375884907734971",
    "1.96741309291937254695691385086640955577913677650721797388925869166262",
    "0.4423927296891303652127921121649149756067792166095897464504673367549381",
    "0.06888133611183684871230438107282591493909588581208163506199271252596275",
    "-0.9080170423122439372474149198091573650033191164448485738458982064476153",
    "1.601264309168378858720067946043111874788306154361262945104133327900399",
    "-2.965511402916696070566417411079227603677344903380707931512644006528885",
    "-0.3553147003321321197657523161036051344090624061207248973760440625681178",
    "-4.134294484518101971403648769799061299819080437794850672641518641111773",
    "2.133069343554831395610673985338309319801553223607025622510304263176196",
    "0.6977618681059961899661227566587563370654608772817981421262742415089372",
    "0.1119331621598179266701570587894247787117356387707598504158907220526787",
]


def cdiv(a: int, b: int) -> int:
    """Exact ceil(a / b) for arbitrary signed Python integers (b != 0)."""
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
        """Outward enclosure of exact closed ball [Fraction(s) - 1/rad_den, Fraction(s) + 1/rad_den]."""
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

    def div_pos_int(self, k: int) -> "IV":
        if k <= 0:
            raise ValueError("div_pos_int requires positive integer divisor")
        return IV(self.lo // k, -((-self.hi) // k))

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

    def mid_int(self) -> int:
        return (self.lo + self.hi) >> 1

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

    def fmt_outward_fixed(self, dec: int) -> str:
        """Exact outward-rounded fixed-decimal enclosure [lo_dec, hi_dec] using integer math only."""
        scale = 10 ** dec
        lo_s = (self.lo * scale) // ONE
        hi_s = cdiv(self.hi * scale, ONE)
        def _fmt(v: int) -> str:
            sign = "-" if v < 0 else ""
            av = -v if v < 0 else v
            ip, fp = divmod(av, scale)
            return f"{sign}{ip}.{fp:0{dec}d}"
        return f"[{_fmt(lo_s)}, {_fmt(hi_s)}]"

    def fmt_outward_sci(self, sig: int = 12) -> str:
        """Exact outward-rounded scientific-notation enclosure [lo_sci, hi_sci] using integer math only."""
        def _fmt_end(v: int, round_up: bool) -> str:
            if v == 0:
                return "0." + "0" * sig + "e+00"
            neg = v < 0
            av = -v if neg else v
            # Find integer exponent e such that 10^e <= av / ONE < 10^(e+1)
            approx_e = int(math.floor(math.log10(av) - PREC * math.log10(2)))
            # Exact integer adjustment of exponent
            def _pow10_ge(e_val: int) -> bool:
                if e_val >= 0:
                    return av >= (ONE * (10 ** e_val))
                return (av * (10 ** (-e_val))) >= ONE
            e = approx_e
            while not _pow10_ge(e):
                e -= 1
            while _pow10_ge(e + 1):
                e += 1
            # Scale av/ONE into mantissa with `sig` digits after decimal point: M = av * 10^(sig - e) / ONE
            shift = sig - e
            if shift >= 0:
                num, den = av * (10 ** shift), ONE
            else:
                num, den = av, ONE * (10 ** (-shift))
            # Outward rounding: if neg, round_up means smaller magnitude (floor); else larger magnitude (ceil)
            if (round_up and not neg) or ((not round_up) and neg):
                m = cdiv(num, den)
            else:
                m = num // den
            limit = 10 ** (sig + 1)
            if m >= limit:
                m = cdiv(m, 10) if ((round_up and not neg) or ((not round_up) and neg)) else (m // 10)
                e += 1
            s_m = f"{m:0{sig + 1}d}"
            sgn = "-" if neg else "+"
            return f"{sgn}{s_m[0]}.{s_m[1:]}e{e:+03d}"
        return f"[{_fmt_end(self.lo, False)}, {_fmt_end(self.hi, True)}]"


def fmt_upper_sci(val_int: int, sig: int = 3) -> str:
    """Exact integer ceiling scientific upper bound for val_int * 2^-PREC >= 0."""
    if val_int == 0:
        return "0." + "0" * sig + "e+00"
    assert val_int > 0
    approx_e = int(math.floor(math.log10(val_int) - PREC * math.log10(2)))
    def _pow10_ge(e_val: int) -> bool:
        if e_val >= 0:
            return val_int >= (ONE * (10 ** e_val))
        return (val_int * (10 ** (-e_val))) >= ONE
    e = approx_e
    while not _pow10_ge(e):
        e -= 1
    while _pow10_ge(e + 1):
        e += 1
    shift = sig - e
    if shift >= 0:
        m = cdiv(val_int * (10 ** shift), ONE)
    else:
        m = cdiv(val_int, ONE * (10 ** (-shift)))
    if m >= 10 ** (sig + 1):
        m = cdiv(m, 10)
        e += 1
    s_m = f"{m:0{sig + 1}d}"
    return f"{s_m[0]}.{s_m[1:]}e{e:+03d}"


IV_ZERO = IV(0, 0)
IV_ONE = IV(ONE, ONE)
IV_HALF = IV(ONE >> 1, ONE >> 1)
IV_TWO = IV(2 << PREC, 2 << PREC)


class CIV:
    """Outward-rounded complex interval re + i*im."""

    __slots__ = ("re", "im")

    def __init__(self, re: IV, im: IV = IV_ZERO):
        self.re = re
        self.im = im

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


ZERO_D = (IV_ZERO,) * N_VAR


class AD:
    """Real interval with N_VAR outward-rounded partial derivatives."""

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

    def div_pos_int(self, k: int) -> "AD":
        return AD(self.v.div_pos_int(k), tuple(x.div_pos_int(k) for x in self.d))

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
AD_HALF = AD(IV_HALF, ZERO_D)
AD_TWO = AD(IV_TWO, ZERO_D)


class CAD:
    """Complex Forward-AD number re + i*im with AD components."""

    __slots__ = ("re", "im")

    def __init__(self, re: AD, im: AD = AD_ZERO):
        self.re = re
        self.im = im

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


def self_test_primitives() -> None:
    """Verify outward rounding and Forward-AD rules across sign cases."""
    a = IV.from_frac(1, 3)
    assert (a.lo * 3) <= ONE <= (a.hi * 3) and a.hi == a.lo + 1
    b = IV.from_frac(-1, 3)
    assert (b.lo * 3) <= -ONE <= (b.hi * 3) and b.hi == b.lo + 1
    # Division across all 4 sign cases (positive/negative numerator & denominator)
    for num_a, den_a in [(7, 3), (-7, 3), (0, 1)]:
        for num_b, den_b in [(5, 7), (-5, 7)]:
            iv_a = IV.from_frac(num_a, den_a)
            iv_b = IV.from_frac(num_b, den_b)
            q = iv_a / iv_b
            exact_q = Fraction(num_a, den_a) / Fraction(num_b, den_b)
            assert Fraction(q.lo, ONE) <= exact_q <= Fraction(q.hi, ONE)
    # Crossing-zero numerator divided by negative interval
    mix = IV(-5 << (PREC - 2), 3 << (PREC - 2))
    neg = IV(-7 << (PREC - 2), -2 << (PREC - 2))
    q_mix = mix / neg
    for x_num in [Fraction(-5, 4), Fraction(0), Fraction(3, 4)]:
        for y_den in [Fraction(-7, 4), Fraction(-2, 4)]:
            assert Fraction(q_mix.lo, ONE) <= x_num / y_den <= Fraction(q_mix.hi, ONE)
    # Square and square root
    s = IV(-3 << (PREC - 1), 2 << (PREC - 1)).sqr()
    assert s.lo == 0 and Fraction(s.hi, ONE) >= Fraction(9, 4)
    r2 = IV_TWO.sqrt()
    assert (r2.lo * r2.lo) <= (2 << (2 * PREC)) <= (r2.hi * r2.hi)
    # Forward-AD product, quotient, and sqrt check at x = 9/4: d/dx (x*sqrt(x)) = (3/2)*sqrt(x) = 9/4
    x_ad = AD.var(IV.from_frac(9, 4), 0)
    y_ad = x_ad * x_ad.sqrt()
    assert Fraction(y_ad.v.lo, ONE) <= Fraction(27, 8) <= Fraction(y_ad.v.hi, ONE)
    assert Fraction(y_ad.d[0].lo, ONE) <= Fraction(9, 4) <= Fraction(y_ad.d[0].hi, ONE)
    z_ad = AD_ONE / x_ad
    assert Fraction(z_ad.d[0].lo, ONE) <= Fraction(-16, 81) <= Fraction(z_ad.d[0].hi, ONE)


# =============================================================================
# Bi-Hopf Chart H_{1,2}^{(4)} and Planar Quartic Focal-Value Recursion
# Monomial order: [1, x, y, x^2, x*y, y^2, x^3, x^2*y, x*y^2, y^3]
# =============================================================================

def z14_to_pq_iv(z):
    """Exact rational Bi-Hopf map in IV arithmetic (y2 = 2, p6 = 1)."""
    x2 = z[0]
    p = [IV_ZERO] * 10
    q = [IV_ZERO] * 10
    p[3], p[4], p[5], p[6], p[7], p[8], p[9] = z[1], z[2], z[3], IV_ONE, z[4], z[5], z[6]
    q[3], q[4], q[5], q[6], q[7], q[8], q[9] = z[7], z[8], z[9], z[10], z[11], z[12], z[13]

    def tail_at(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[3] * x2_ + c[4] * xy + c[5] * y2_
                + c[6] * (x2_ * x) + c[7] * (x2_ * y) + c[8] * (x * y2_) + c[9] * (y2_ * y))

    def dx_tail(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[3].scale_int(2) * x + c[4] * y
                + c[6].scale_int(3) * x2_ + c[7].scale_int(2) * xy + c[8] * y2_)

    def dy_tail(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[4] * x + c[5].scale_int(2) * y
                + c[7] * x2_ + c[8].scale_int(2) * xy + c[9].scale_int(3) * y2_)

    rhs1 = -(dx_tail(p, IV_ONE, IV_ONE) + dy_tail(q, IV_ONE, IV_ONE))
    rhs2 = -(x2 * dx_tail(p, x2, IV_TWO) + dy_tail(q, x2, IV_TWO).scale_int(2))
    det_t = IV_TWO - x2
    p[1] = (rhs1.scale_int(2) - rhs2) / det_t
    q[2] = (rhs2 - x2 * rhs1) / det_t

    r1 = -(p[1] + tail_at(p, IV_ONE, IV_ONE))
    r2 = -(x2 * p[1] + tail_at(p, x2, IV_TWO))
    p[2] = r2 - r1
    p[0] = r1 - p[2]

    s1 = -(q[2] + tail_at(q, IV_ONE, IV_ONE))
    s2 = -(q[2].scale_int(2) + tail_at(q, x2, IV_TWO))
    q[1] = (s2 - s1) / (x2 - IV_ONE)
    q[0] = s1 - q[1]
    return p, q


def z14_to_pq_ad(z):
    """Exact rational Bi-Hopf map in AD arithmetic (y2 = 2, p6 = 1)."""
    x2 = z[0]
    p = [AD_ZERO] * 10
    q = [AD_ZERO] * 10
    p[3], p[4], p[5], p[6], p[7], p[8], p[9] = z[1], z[2], z[3], AD_ONE, z[4], z[5], z[6]
    q[3], q[4], q[5], q[6], q[7], q[8], q[9] = z[7], z[8], z[9], z[10], z[11], z[12], z[13]

    def tail_at(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[3] * x2_ + c[4] * xy + c[5] * y2_
                + c[6] * (x2_ * x) + c[7] * (x2_ * y) + c[8] * (x * y2_) + c[9] * (y2_ * y))

    def dx_tail(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[3].scale_int(2) * x + c[4] * y
                + c[6].scale_int(3) * x2_ + c[7].scale_int(2) * xy + c[8] * y2_)

    def dy_tail(c, x, y):
        x2_ = x.sqr()
        y2_ = y.sqr()
        xy = x * y
        return (c[4] * x + c[5].scale_int(2) * y
                + c[7] * x2_ + c[8].scale_int(2) * xy + c[9].scale_int(3) * y2_)

    rhs1 = -(dx_tail(p, AD_ONE, AD_ONE) + dy_tail(q, AD_ONE, AD_ONE))
    rhs2 = -(x2 * dx_tail(p, x2, AD_TWO) + dy_tail(q, x2, AD_TWO).scale_int(2))
    det_t = AD_TWO - x2
    p[1] = (rhs1.scale_int(2) - rhs2) / det_t
    q[2] = (rhs2 - x2 * rhs1) / det_t

    r1 = -(p[1] + tail_at(p, AD_ONE, AD_ONE))
    r2 = -(x2 * p[1] + tail_at(p, x2, AD_TWO))
    p[2] = r2 - r1
    p[0] = r1 - p[2]

    s1 = -(q[2] + tail_at(q, AD_ONE, AD_ONE))
    s2 = -(q[2].scale_int(2) + tail_at(q, x2, AD_TWO))
    q[1] = (s2 - s1) / (x2 - AD_ONE)
    q[0] = s1 - q[1]
    return p, q


def eval_poly_iv(c, x, y):
    x2 = x.sqr()
    y2 = y.sqr()
    xy = x * y
    return (c[0] + c[1] * x + c[2] * y + c[3] * x2 + c[4] * xy + c[5] * y2
            + c[6] * (x2 * x) + c[7] * (x2 * y) + c[8] * (x * y2) + c[9] * (y2 * y))


def eval_kolm4_focal_iv(p, q, x0: IV, y0: IV, max_m: int, verify_identities: bool = False):
    """Evaluate focal values L_1..L_{max_m} at equilibrium (x0, y0) in IV arithmetic."""
    x2, y2, xy = x0.sqr(), y0.sqr(), x0 * y0
    P10 = p[1] + p[3].scale_int(2) * x0 + p[4] * y0 + p[6].scale_int(3) * x2 + p[7].scale_int(2) * xy + p[8] * y2
    P01 = p[2] + p[4] * x0 + p[5].scale_int(2) * y0 + p[7] * x2 + p[8].scale_int(2) * xy + p[9].scale_int(3) * y2
    Pd2 = [p[3] + p[6].scale_int(3) * x0 + p[7] * y0,
           p[4] + p[7].scale_int(2) * x0 + p[8].scale_int(2) * y0,
           p[5] + p[8] * x0 + p[9].scale_int(3) * y0]
    Q10 = q[1] + q[3].scale_int(2) * x0 + q[4] * y0 + q[6].scale_int(3) * x2 + q[7].scale_int(2) * xy + q[8] * y2
    Q01 = q[2] + q[4] * x0 + q[5].scale_int(2) * y0 + q[7] * x2 + q[8].scale_int(2) * xy + q[9].scale_int(3) * y2
    Qd2 = [q[3] + q[6].scale_int(3) * x0 + q[7] * y0,
           q[4] + q[7].scale_int(2) * x0 + q[8].scale_int(2) * y0,
           q[5] + q[8] * x0 + q[9].scale_int(3) * y0]

    a10 = x0 * P10
    a01 = x0 * P01
    b10 = y0 * Q10
    b01 = y0 * Q01
    tr = a10 + b01
    w2 = a10 * b01 - a01 * b10
    assert w2.strictly_pos(), "Equilibrium is not a center-focus (det J <= 0)"
    assert not a01.contains_zero(), "Canonicalization denominator a01 contains zero"
    w = w2.sqrt()

    P2 = [x0 * Pd2[0] + P10, x0 * Pd2[1] + P01, x0 * Pd2[2]]
    P3 = [x0 * p[6] + Pd2[0], x0 * p[7] + Pd2[1], x0 * p[8] + Pd2[2], x0 * p[9]]
    P4 = [p[6], p[7], p[8], p[9], IV_ZERO]
    Q2 = [y0 * Qd2[0], y0 * Qd2[1] + Q10, y0 * Qd2[2] + Q01]
    Q3 = [y0 * q[6], y0 * q[7] + Qd2[0], y0 * q[8] + Qd2[1], y0 * q[9] + Qd2[2]]
    Q4 = [IV_ZERO, q[6], q[7], q[8], q[9]]

    if verify_identities:
        # 1. Equilibrium and zero-trace conditions directly from polynomials (p, q)
        P00 = eval_poly_iv(p, x0, y0)
        Q00 = eval_poly_iv(q, x0, y0)
        assert P00.contains_zero() and Q00.contains_zero(), "Equilibrium residual does not contain 0"
        assert tr.contains_zero(), "Trace residual does not contain 0"
        # 2. Direct check of shifted Taylor expansion at (u, v) = (1, 1) and (1, -2)
        for u_i, v_i in [(1, 1), (1, -2)]:
            u_iv, v_iv = IV.from_int(u_i), IV.from_int(v_i)
            x_t, y_t = x0 + u_iv, y0 + v_iv
            f_dir = x_t * eval_poly_iv(p, x_t, y_t)
            g_dir = y_t * eval_poly_iv(q, x_t, y_t)
            def eval_hom(coeffs, d_deg):
                acc = IV_ZERO
                for j_idx in range(d_deg + 1):
                    mon = IV.from_int((u_i ** (d_deg - j_idx)) * (v_i ** j_idx))
                    acc = acc + coeffs[j_idx] * mon
                return acc
            f_exp = a10 * u_iv + a01 * v_iv + eval_hom(P2, 2) + eval_hom(P3, 3) + eval_hom(P4, 4)
            g_exp = b10 * u_iv + b01 * v_iv + eval_hom(Q2, 2) + eval_hom(Q3, 3) + eval_hom(Q4, 4)
            assert (f_dir - f_exp).contains_zero() and (g_dir - g_exp).contains_zero()
        # 3. Direct check of canonicalization T * J * T^{-1} = [[0, -w], [w, 0]]
        #    T = [[1, 0], [-a10/w, -a01/w]], T^{-1} = [[1, 0], [-a10/a01, -w/a01]]
        t10, t11 = -a10 / w, -a01 / w
        ti10, ti11 = -a10 / a01, -w / a01
        # J * T^{-1}
        m00 = a10 + a01 * ti10
        m01 = a01 * ti11
        m10 = b10 + b01 * ti10
        m11 = b01 * ti11
        # T * (J * T^{-1})
        c00 = m00
        c01 = m01
        c10 = t10 * m00 + t11 * m10
        c11 = t10 * m01 + t11 * m11
        assert c00.contains_zero() and (c01 + w).contains_zero()
        assert (c10 - w).contains_zero() and c11.contains_zero()

    # Complex coordinate z = U + i*V, u = (z+zb)/2, v = ((-a10 + i*w)*z + (-a10 - i*w)*zb)/(2*a01)
    uz = CIV(IV_HALF, IV_ZERO)
    uzb = uz
    inv_2a01 = IV_ONE / a01.scale_int(2)
    vz = CIV((-a10) * inv_2a01, w * inv_2a01)
    vzb = CIV((-a10) * inv_2a01, (-w) * inv_2a01)
    U = [[CIV(IV_ZERO, IV_ZERO)] * 5 for _ in range(5)]
    Vp = [[CIV(IV_ZERO, IV_ZERO)] * 5 for _ in range(5)]
    U[0][0] = CIV(IV_ONE, IV_ZERO)
    Vp[0][0] = CIV(IV_ONE, IV_ZERO)
    U[1][0], U[1][1] = uz, uzb
    Vp[1][0], Vp[1][1] = vz, vzb
    for d in range(2, 5):
        for r in range(d):
            U[d][r] = U[d][r] + U[d - 1][r] * uz
            U[d][r + 1] = U[d][r + 1] + U[d - 1][r] * uzb
            Vp[d][r] = Vp[d][r] + Vp[d - 1][r] * vz
            Vp[d][r + 1] = Vp[d][r + 1] + Vp[d - 1][r] * vzb

    inv_w2 = IV_ONE / w2
    fu = CIV(w * inv_w2, (-a10) * inv_w2)
    fv = CIV(IV_ZERO, (-a01) * inv_w2)

    def build_C(d, Pd, Qd):
        Cd = [CIV(IV_ZERO, IV_ZERO) for _ in range(d + 1)]
        for j in range(d + 1):
            a_deg, b_deg = d - j, j
            fac = fu.mul_iv(Pd[j]) + fv.mul_iv(Qd[j])
            for r1 in range(a_deg + 1):
                for r2 in range(b_deg + 1):
                    Cd[r1 + r2] = Cd[r1 + r2] + fac * (U[a_deg][r1] * Vp[b_deg][r2])
        Cbd = [Cd[d - r].conj() for r in range(d + 1)]
        return Cd, Cbd

    C2, C2b = build_C(2, P2, Q2)
    C3, C3b = build_C(3, P3, Q3)
    C4, C4b = build_C(4, P4, Q4)

    Nd = 2 * max_m + 2
    W = [[CIV(IV_ZERO, IV_ZERO) for _ in range(n + 1)] for n in range(Nd + 1)]
    W[2][1] = CIV(IV_ONE, IV_ZERO)
    Ls = []
    max_im_abs = 0
    for n in range(3, Nd + 1):
        R = [CIV(IV_ZERO, IV_ZERO) for _ in range(n + 1)]
        for k in range(n):
            c = W[n - 1][k]
            j = n - 1 - k
            if j > 0:
                vj = c.scale_int(j)
                for r in range(3):
                    R[k + r] = R[k + r] + vj * C2[r]
            if k > 0:
                vk = c.scale_int(k)
                for r in range(3):
                    R[k - 1 + r] = R[k - 1 + r] + vk * C2b[r]
        if n >= 4:
            for k in range(n - 1):
                c = W[n - 2][k]
                j = n - 2 - k
                if j > 0:
                    vj = c.scale_int(j)
                    for r in range(4):
                        R[k + r] = R[k + r] + vj * C3[r]
                if k > 0:
                    vk = c.scale_int(k)
                    for r in range(4):
                        R[k - 1 + r] = R[k - 1 + r] + vk * C3b[r]
        if n >= 5:
            for k in range(n - 2):
                c = W[n - 3][k]
                j = n - 3 - k
                if j > 0:
                    vj = c.scale_int(j)
                    for r in range(5):
                        R[k + r] = R[k + r] + vj * C4[r]
                if k > 0:
                    vk = c.scale_int(k)
                    for r in range(5):
                        R[k - 1 + r] = R[k - 1 + r] + vk * C4b[r]
        if n % 2 == 0:
            res = R[n // 2]
            assert res.im.contains_zero(), f"Resonant term Im(R[{n//2}]) at deg {n} does not contain 0"
            im_u = res.im.abs_upper()
            if im_u > max_im_abs:
                max_im_abs = im_u
            Ls.append(res.re)
            if n == Nd:
                break
        for k in range(n + 1):
            j = n - k
            if j == k:
                W[n][k] = CIV(IV_ZERO, IV_ZERO)
            elif j > k:
                d_int = j - k
                W[n][k] = CIV((-R[k].im).div_pos_int(d_int), R[k].re.div_pos_int(d_int))
            else:
                d_int = k - j
                W[n][k] = CIV(R[k].im.div_pos_int(d_int), (-R[k].re).div_pos_int(d_int))
    return Ls, w2, a01, max_im_abs


def eval_kolm4_focal_ad(p, q, x0: AD, y0: AD, max_m: int):
    """Forward-AD evaluation of L_1..L_{max_m} at equilibrium (x0, y0)."""
    x2, y2, xy = x0.sqr(), y0.sqr(), x0 * y0
    P10 = p[1] + p[3].scale_int(2) * x0 + p[4] * y0 + p[6].scale_int(3) * x2 + p[7].scale_int(2) * xy + p[8] * y2
    P01 = p[2] + p[4] * x0 + p[5].scale_int(2) * y0 + p[7] * x2 + p[8].scale_int(2) * xy + p[9].scale_int(3) * y2
    Pd2 = [p[3] + p[6].scale_int(3) * x0 + p[7] * y0,
           p[4] + p[7].scale_int(2) * x0 + p[8].scale_int(2) * y0,
           p[5] + p[8] * x0 + p[9].scale_int(3) * y0]
    Q10 = q[1] + q[3].scale_int(2) * x0 + q[4] * y0 + q[6].scale_int(3) * x2 + q[7].scale_int(2) * xy + q[8] * y2
    Q01 = q[2] + q[4] * x0 + q[5].scale_int(2) * y0 + q[7] * x2 + q[8].scale_int(2) * xy + q[9].scale_int(3) * y2
    Qd2 = [q[3] + q[6].scale_int(3) * x0 + q[7] * y0,
           q[4] + q[7].scale_int(2) * x0 + q[8].scale_int(2) * y0,
           q[5] + q[8] * x0 + q[9].scale_int(3) * y0]

    a10 = x0 * P10
    a01 = x0 * P01
    b10 = y0 * Q10
    b01 = y0 * Q01
    w2 = a10 * b01 - a01 * b10
    w = w2.sqrt()

    P2 = [x0 * Pd2[0] + P10, x0 * Pd2[1] + P01, x0 * Pd2[2]]
    P3 = [x0 * p[6] + Pd2[0], x0 * p[7] + Pd2[1], x0 * p[8] + Pd2[2], x0 * p[9]]
    P4 = [p[6], p[7], p[8], p[9], AD_ZERO]
    Q2 = [y0 * Qd2[0], y0 * Qd2[1] + Q10, y0 * Qd2[2] + Q01]
    Q3 = [y0 * q[6], y0 * q[7] + Qd2[0], y0 * q[8] + Qd2[1], y0 * q[9] + Qd2[2]]
    Q4 = [AD_ZERO, q[6], q[7], q[8], q[9]]

    uz = CAD(AD_HALF, AD_ZERO)
    uzb = uz
    inv_2a01 = AD_ONE / a01.scale_int(2)
    vz = CAD((-a10) * inv_2a01, w * inv_2a01)
    vzb = CAD((-a10) * inv_2a01, (-w) * inv_2a01)
    U = [[CAD(AD_ZERO, AD_ZERO)] * 5 for _ in range(5)]
    Vp = [[CAD(AD_ZERO, AD_ZERO)] * 5 for _ in range(5)]
    U[0][0] = CAD(AD_ONE, AD_ZERO)
    Vp[0][0] = CAD(AD_ONE, AD_ZERO)
    U[1][0], U[1][1] = uz, uzb
    Vp[1][0], Vp[1][1] = vz, vzb
    for d in range(2, 5):
        for r in range(d):
            U[d][r] = U[d][r] + U[d - 1][r] * uz
            U[d][r + 1] = U[d][r + 1] + U[d - 1][r] * uzb
            Vp[d][r] = Vp[d][r] + Vp[d - 1][r] * vz
            Vp[d][r + 1] = Vp[d][r + 1] + Vp[d - 1][r] * vzb

    inv_w2 = AD_ONE / w2
    fu = CAD(w * inv_w2, (-a10) * inv_w2)
    fv = CAD(AD_ZERO, (-a01) * inv_w2)

    def build_C(d, Pd, Qd):
        Cd = [CAD(AD_ZERO, AD_ZERO) for _ in range(d + 1)]
        for j in range(d + 1):
            a_deg, b_deg = d - j, j
            fac = fu.mul_ad(Pd[j]) + fv.mul_ad(Qd[j])
            for r1 in range(a_deg + 1):
                for r2 in range(b_deg + 1):
                    Cd[r1 + r2] = Cd[r1 + r2] + fac * (U[a_deg][r1] * Vp[b_deg][r2])
        Cbd = [Cd[d - r].conj() for r in range(d + 1)]
        return Cd, Cbd

    C2, C2b = build_C(2, P2, Q2)
    C3, C3b = build_C(3, P3, Q3)
    C4, C4b = build_C(4, P4, Q4)

    Nd = 2 * max_m + 2
    W = [[CAD(AD_ZERO, AD_ZERO) for _ in range(n + 1)] for n in range(Nd + 1)]
    W[2][1] = CAD(AD_ONE, AD_ZERO)
    Ls = []
    for n in range(3, Nd + 1):
        R = [CAD(AD_ZERO, AD_ZERO) for _ in range(n + 1)]
        for k in range(n):
            c = W[n - 1][k]
            j = n - 1 - k
            if j > 0:
                vj = c.scale_int(j)
                for r in range(3):
                    R[k + r] = R[k + r] + vj * C2[r]
            if k > 0:
                vk = c.scale_int(k)
                for r in range(3):
                    R[k - 1 + r] = R[k - 1 + r] + vk * C2b[r]
        if n >= 4:
            for k in range(n - 1):
                c = W[n - 2][k]
                j = n - 2 - k
                if j > 0:
                    vj = c.scale_int(j)
                    for r in range(4):
                        R[k + r] = R[k + r] + vj * C3[r]
                if k > 0:
                    vk = c.scale_int(k)
                    for r in range(4):
                        R[k - 1 + r] = R[k - 1 + r] + vk * C3b[r]
        if n >= 5:
            for k in range(n - 2):
                c = W[n - 3][k]
                j = n - 3 - k
                if j > 0:
                    vj = c.scale_int(j)
                    for r in range(5):
                        R[k + r] = R[k + r] + vj * C4[r]
                if k > 0:
                    vk = c.scale_int(k)
                    for r in range(5):
                        R[k - 1 + r] = R[k - 1 + r] + vk * C4b[r]
        if n % 2 == 0:
            Ls.append(R[n // 2].re)
            if n == Nd:
                break
        for k in range(n + 1):
            j = n - k
            if j == k:
                W[n][k] = CAD(AD_ZERO, AD_ZERO)
            elif j > k:
                d_int = j - k
                W[n][k] = CAD((-R[k].im).div_pos_int(d_int), R[k].re.div_pos_int(d_int))
            else:
                d_int = k - j
                W[n][k] = CAD(R[k].im.div_pos_int(d_int), (-R[k].re).div_pos_int(d_int))
    return Ls


def verify_analytic_benchmarks() -> None:
    """Validate focal-value recursion on two exact analytic Kolmogorov systems."""
    # Benchmark 1: Classical Lotka-Volterra center P = 1 - y, Q = x - 1 at (1, 1) -> L_1..L_8 == 0
    p_lv = [IV.from_int(c) for c in (1, 0, -1, 0, 0, 0, 0, 0, 0, 0)]
    q_lv = [IV.from_int(c) for c in (-1, 1, 0, 0, 0, 0, 0, 0, 0, 0)]
    L_lv, w2_lv, _, _ = eval_kolm4_focal_iv(p_lv, q_lv, IV_ONE, IV_ONE, 8, verify_identities=True)
    assert w2_lv.lo == ONE and w2_lv.hi == ONE
    for idx, lv in enumerate(L_lv, 1):
        assert lv.contains_zero() and lv.width_float() < 1e-100, f"LV center L_{idx} nonzero!"

    # Benchmark 2: Quartic perturbation P = (1 - y) + (x - 1)^3, Q = x - 1 at (1, 1)
    # du/dt = -v - uv + u^3 + u^4, dv/dt = u + uv -> exact L_1 = 3/4 (polar avg of 2*cos^4 t)
    p_q = [IV.from_int(c) for c in (0, 3, -1, -3, 0, 0, 1, 0, 0, 0)]
    q_q = [IV.from_int(c) for c in (-1, 1, 0, 0, 0, 0, 0, 0, 0, 0)]
    L_q, _, _, _ = eval_kolm4_focal_iv(p_q, q_q, IV_ONE, IV_ONE, 2, verify_identities=True)
    exact_3_4 = IV.from_frac(3, 4)
    assert (L_q[0] - exact_3_4).contains_zero() and L_q[0].width_float() < 1e-100


def compute_dyadic_preconditioner(J_iv):
    """Compute an explicit exact dyadic rational preconditioner R ~ mid(J_iv)^{-1}
    represented as exact singleton IVs (k * 2^-PREC).
    Note: Soundness of Krawczyk's theorem does not depend on how R is constructed;
    R is verified explicitly in outward-rounded IV arithmetic below.
    """
    n = len(J_iv)
    # Use exact high-precision scaled integer arithmetic (S_BITS = 200 fractional bits)
    S_BITS = 200
    SHIFT_DOWN = PREC - S_BITS
    M = [[J_iv[i][j].mid_int() >> SHIFT_DOWN for j in range(n)] for i in range(n)]
    Aug = [M[i] + [(1 << S_BITS) if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(Aug[r][col]))
        assert Aug[piv][col] != 0, "Midpoint Jacobian appears singular"
        if piv != col:
            Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        for r in range(n):
            if r == col:
                continue
            fac = Aug[r][col]
            if fac == 0:
                continue
            row_c = Aug[col]
            row_r = Aug[r]
            for c in range(col, 2 * n):
                row_r[c] = row_r[c] - (fac * row_c[c]) // pv
    # Extract R entries scaled to exact PREC bits (singleton IVs)
    R_iv = []
    for i in range(n):
        pv = Aug[i][i]
        row = []
        for j in range(n):
            val_prec = (Aug[i][n + j] << PREC) // pv
            row.append(IV(val_prec, val_prec))
        R_iv.append(row)
    return R_iv


def main() -> None:
    t0 = time.perf_counter()

    # 1. Self-test interval and Forward-AD arithmetic
    self_test_primitives()

    # 2. Validate focal-value convention on exact analytic Kolmogorov benchmarks
    verify_analytic_benchmarks()

    # 3. Construct exact rational center z_0 and outward enclosure X >= B = z_0 + [-Delta, Delta]^14
    z0_iv = [IV.from_decimal_str(s) for s in Z0_STRS]
    X_iv = [IV.ball_from_decimal(s, DELTA_DEN) for s in Z0_STRS]

    # 4. Certify positive quadrant, distinct equilibria, disk radius 1/4 margin, and trace-block transversality on X
    x2_box = X_iv[0]
    assert (x2_box - IV_HALF).strictly_pos(), "x2 not strictly > 1/2 (needed for U_2 = B(E_2, 1/4) subset R_{>0}^2)"
    assert (IV_ONE - x2_box).strictly_pos(), "x2 not strictly separated from 1"
    trace_block_det_2 = IV_TWO - x2_box  # det [[1, 1], [x2, 2]] = 2 - x2
    assert trace_block_det_2.strictly_pos(), "Trace block determinant not strictly positive"
    alpha_block_det = trace_block_det_2.div_pos_int(4)  # det d(alpha_1, alpha_2)/d(dp1, dq2) = (2 - x2)/4
    assert alpha_block_det.strictly_pos()

    # 5. Evaluate polynomials (p, q) and focal values on X (IV) and at z_0 (IV)
    p_X, q_X = z14_to_pq_iv(X_iv)
    L1_X, w1_sq_X, a01_1_X, im1_X = eval_kolm4_focal_iv(p_X, q_X, IV_ONE, IV_ONE, 8, verify_identities=True)
    L2_X, w2_sq_X, a01_2_X, im2_X = eval_kolm4_focal_iv(p_X, q_X, x2_box, IV_TWO, 8, verify_identities=True)

    # Strict nonvanishing of BOTH 8th focal values across the entire box X!
    L1_8_X = L1_X[7]
    L2_8_X = L2_X[7]
    assert L1_8_X.strictly_pos(), f"L1_8(X) not strictly positive: {L1_8_X.to_float_pair()}"
    assert L2_8_X.strictly_neg(), f"L2_8(X) not strictly negative: {L2_8_X.to_float_pair()}"

    # Point residual F(z_0)
    p_0, q_0 = z14_to_pq_iv(z0_iv)
    L1_0, _, _, _ = eval_kolm4_focal_iv(p_0, q_0, IV_ONE, IV_ONE, 7, verify_identities=False)
    L2_0, _, _, _ = eval_kolm4_focal_iv(p_0, q_0, z0_iv[0], IV_TWO, 7, verify_identities=False)
    F0 = L1_0 + L2_0

    # 6. Forward-AD interval Jacobian [DF(X)] in IR^{14x14} over the entire box X
    X_ad = [AD.var(X_iv[i], i) for i in range(N_VAR)]
    p_ad, q_ad = z14_to_pq_ad(X_ad)
    L1_ad = eval_kolm4_focal_ad(p_ad, q_ad, AD_ONE, AD_ONE, 7)
    L2_ad = eval_kolm4_focal_ad(p_ad, q_ad, X_ad[0], AD_TWO, 7)
    F_ad = L1_ad + L2_ad
    # Verify exact consistency between IV and AD value channels across X
    F_X = L1_X[:7] + L2_X[:7]
    for i in range(N_VAR):
        assert F_ad[i].v.lo == F_X[i].lo and F_ad[i].v.hi == F_X[i].hi, f"IV/AD value mismatch at component {i}"
    J_X = [list(F_ad[i].d) for i in range(N_VAR)]

    # 7. Exact dyadic preconditioner R and exact integer-arithmetic Krawczyk verification
    R_iv = compute_dyadic_preconditioner(J_X)

    # Contraction factor q = ||I - R [DF(X)]||_inf
    q_int = 0
    for i in range(N_VAR):
        row_sum = 0
        for j in range(N_VAR):
            acc = IV_ONE if i == j else IV_ZERO
            for k in range(N_VAR):
                acc = acc - R_iv[i][k] * J_X[k][j]
            row_sum += acc.abs_upper()
        if row_sum > q_int:
            q_int = row_sum

    # Center Newton step y = ||R F(z_0)||_inf
    y_int = 0
    for i in range(N_VAR):
        acc = IV_ZERO
        for k in range(N_VAR):
            acc = acc + R_iv[i][k] * F0[k]
        u = acc.abs_upper()
        if u > y_int:
            y_int = u

    # Exact integer Krawczyk inequalities (ZERO floating-point decisions!):
    #   (i)  q < 1  <==>  q_int < 2^PREC
    #   (ii) y + q*Delta < Delta  <==>  y_int * DELTA_DEN + q_int < 2^PREC
    assert q_int < ONE, f"Krawczyk contraction failed: q >= 1 ({math.ldexp(q_int, -PREC):.3e})"
    krawczyk_lhs = y_int * DELTA_DEN + q_int
    assert krawczyk_lhs < ONE, "Krawczyk self-mapping failed: ||R F(z_0)|| + q*Delta >= Delta"

    elapsed = time.perf_counter() - t0
    print(f"Certified planar quartic Kolmogorov bi-focus (8, 8) -> H_K(4) >= 16 in {elapsed:.2f}s")
    print(f"  Precision: PREC = {PREC} bits (~120 decimal digits), box radius Delta = 10^-{DELTA_EXP}")
    print(f"  Equilibria: E_1 = (1, 1), E_2 = (x_2*, 2) with x_2 in {x2_box.fmt_outward_fixed(15)}")
    print(f"  det J(E_1) = w_1^2 in {w1_sq_X.fmt_outward_fixed(12)} > 0")
    print(f"  det J(E_2) = w_2^2 in {w2_sq_X.fmt_outward_fixed(12)} > 0")
    print(f"  2x2 trace-block det d(alpha_1,alpha_2)/d(dp1,dq2) = (2-x_2)/4 in {alpha_block_det.fmt_outward_fixed(12)} > 0")
    print(f"  Max resonant imaginary bound on X: <= {fmt_upper_sci(max(im1_X, im2_X), 3)} (all 16 intervals contain 0)")
    print(f"  L_8^(1)(X) in {L1_8_X.fmt_outward_sci(12)} > 0")
    print(f"  L_8^(2)(X) in {L2_8_X.fmt_outward_sci(12)} < 0")
    print(f"  Krawczyk contraction q = ||I - R [DF(X)]||_inf <= {fmt_upper_sci(q_int, 3)} < 1")
    print(f"  Center step ||R F(z_0)||_inf <= {fmt_upper_sci(y_int, 3)}")
    print(f"  Self-mapping ratio (||R F(z_0)|| + q*Delta) / Delta <= {fmt_upper_sci(krawczyk_lhs, 3)} < 1")
    # Final JSON line required by tools/biology_claim.py (certified integer lower bound N = 16)
    print(json.dumps({"interval": ["16", "16"]}))


if __name__ == "__main__":
    main()
