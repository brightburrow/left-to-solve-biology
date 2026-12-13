#!/usr/bin/env python3
"""Certified lower and upper bounds for A_4^GC(13, 8, 6): 183 <= A_4^GC(13, 8, 6) <= 767.

Pure Python standard-library, exact integer verifier for the constant-GC DNA code cell
(table = A4^GC, n = 13, d = 8, w = 6).

Lower bound (183):
  Verifies an explicit list WORDS of 183 distinct length-13 strings over {A, C, G, T},
  each having exact GC-content 6, with exhaustive pairwise Hamming distance >= 8 across
  all C(183, 2) = 16,653 unordered pairs.

  Algebraic decomposition (also verified independently below):
    - WORDS[0:78]    : full 78-word orbit of "AACAGTCCCGTTT" under the Frobenius group
                       F_78 = Z_13 |> Z_6 = <i -> i + 1, i -> 4*i (mod 13)>.
    - WORDS[78:156]  : full 78-word orbit of "AACCTTGTACGTC" under F_78.
    - WORDS[156:183] : 27 additional codewords in the residual compatibility graph of
                       the 156-word F_78 core (improving the exact F_78 optimum 182 =
                       78 + 78 + 26 by 1).

  Previous world records for A_4^GC(13, 8, 6):
    - 134 (Gaborit-King table, 2010)
    - 137 (owhs/DNA_GC_codes_2026, October 2026)
  This code establishes A_4^GC(13, 8, 6) >= 183 (+46 codewords, +33.6% over 137).

Upper bound (767):
  Proves A_4^GC(13, 8, 6) <= 767 in exact integer arithmetic via King's discrete Plotkin
  bound (O. D. King, Electron. J. Combin. 10, 2003, Theorem 4) at n = 10 and King's
  Johnson-type recursion (Theorem 2) from n = 10 to n = 13.
"""
from collections import Counter
import json
import sys

TABLE = "A4^GC"
N = 13
D = 8
W = 6

# Explicit list of 183 length-13 constant-GC (w = 6) DNA codewords at pairwise distance >= 8.
WORDS = [
    # Orbit 1 under F_78 = Z_13 |> Z_6 (78 words; min lex representative "AACAGTCCCGTTT")
    "AACAGTCCCGTTT", "AACGTCTCTAGCT", "AATCGATCTCTGC", "AATTTGCCCTGAC", "ACAATTTGCCCTG",
    "ACAGTCCCGTTTA", "ACGTCTCTAGCTA", "ACTCCTATGAGCT", "AGCTAACGTCTCT", "AGCTACTCCTATG",
    "AGTATCCTCATCG", "AGTCCCGTTTAAC", "ATCCTCATCGAGT", "ATCGAGTATCCTC", "ATCGATCTCTGCA",
    "ATCTCTGCAATCG", "ATGAGCTACTCCT", "ATTTGCCCTGACA", "CAATCGATCTCTG", "CAATTTGCCCTGA",
    "CAGTCCCGTTTAA", "CATCGAGTATCCT", "CCCGTTTAACAGT", "CCCTGACAATTTG", "CCGTTTAACAGTC",
    "CCTATGAGCTACT", "CCTCATCGAGTAT", "CCTGACAATTTGC", "CGAGTATCCTCAT", "CGATCTCTGCAAT",
    "CGTCTCTAGCTAA", "CGTTTAACAGTCC", "CTAACGTCTCTAG", "CTACTCCTATGAG", "CTAGCTAACGTCT",
    "CTATGAGCTACTC", "CTCATCGAGTATC", "CTCCTATGAGCTA", "CTCTAGCTAACGT", "CTCTGCAATCGAT",
    "CTGACAATTTGCC", "CTGCAATCGATCT", "GACAATTTGCCCT", "GAGCTACTCCTAT", "GAGTATCCTCATC",
    "GATCTCTGCAATC", "GCAATCGATCTCT", "GCCCTGACAATTT", "GCTAACGTCTCTA", "GCTACTCCTATGA",
    "GTATCCTCATCGA", "GTCCCGTTTAACA", "GTCTCTAGCTAAC", "GTTTAACAGTCCC", "TAACAGTCCCGTT",
    "TAACGTCTCTAGC", "TACTCCTATGAGC", "TAGCTAACGTCTC", "TATCCTCATCGAG", "TATGAGCTACTCC",
    "TCATCGAGTATCC", "TCCCGTTTAACAG", "TCCTATGAGCTAC", "TCCTCATCGAGTA", "TCGAGTATCCTCA",
    "TCGATCTCTGCAA", "TCTAGCTAACGTC", "TCTCTAGCTAACG", "TCTCTGCAATCGA", "TCTGCAATCGATC",
    "TGACAATTTGCCC", "TGAGCTACTCCTA", "TGCAATCGATCTC", "TGCCCTGACAATT", "TTAACAGTCCCGT",
    "TTGCCCTGACAAT", "TTTAACAGTCCCG", "TTTGCCCTGACAA",
    # Orbit 2 under F_78 = Z_13 |> Z_6 (78 words; min lex representative "AACCTTGTACGTC")
    "AACCTTGTACGTC", "AACTGCATGTTCC", "ACCTTCGGATCAT", "ACCTTGTACGTCA", "ACGCCCTATATTG",
    "ACGTCAACCTTGT", "ACTAGGCTTCCAT", "ACTGCATGTTCCA", "AGGCTTCCATACT", "AGTTATATCCCGC",
    "ATACCTTCGGATC", "ATACTAGGCTTCC", "ATATCCCGCAGTT", "ATATTGACGCCCT", "ATCATACCTTCGG",
    "ATCCCGCAGTTAT", "ATGTTCCAACTGC", "ATTGACGCCCTAT", "CAACCTTGTACGT", "CAACTGCATGTTC",
    "CAGTTATATCCCG", "CATACCTTCGGAT", "CATACTAGGCTTC", "CATGTTCCAACTG", "CCAACTGCATGTT",
    "CCATACTAGGCTT", "CCCGCAGTTATAT", "CCCTATATTGACG", "CCGCAGTTATATC", "CCTATATTGACGC",
    "CCTTCGGATCATA", "CCTTGTACGTCAA", "CGCAGTTATATCC", "CGCCCTATATTGA", "CGGATCATACCTT",
    "CGTCAACCTTGTA", "CTAGGCTTCCATA", "CTATATTGACGCC", "CTGCATGTTCCAA", "CTTCCATACTAGG",
    "CTTCGGATCATAC", "CTTGTACGTCAAC", "GACGCCCTATATT", "GATCATACCTTCG", "GCAGTTATATCCC",
    "GCATGTTCCAACT", "GCCCTATATTGAC", "GCTTCCATACTAG", "GGATCATACCTTC", "GGCTTCCATACTA",
    "GTACGTCAACCTT", "GTCAACCTTGTAC", "GTTATATCCCGCA", "GTTCCAACTGCAT", "TACCTTCGGATCA",
    "TACGTCAACCTTG", "TACTAGGCTTCCA", "TAGGCTTCCATAC", "TATATCCCGCAGT", "TATATTGACGCCC",
    "TATCCCGCAGTTA", "TATTGACGCCCTA", "TCAACCTTGTACG", "TCATACCTTCGGA", "TCCAACTGCATGT",
    "TCCATACTAGGCT", "TCCCGCAGTTATA", "TCGGATCATACCT", "TGACGCCCTATAT", "TGCATGTTCCAAC",
    "TGTACGTCAACCT", "TGTTCCAACTGCA", "TTATATCCCGCAG", "TTCCAACTGCATG", "TTCCATACTAGGC",
    "TTCGGATCATACC", "TTGACGCCCTATA", "TTGTACGTCAACC",
    # Residual extension compatible with the 156-word F_78 core (27 words)
    "AAGACGAAAGACG", "ACACAGGGGAAAA", "AGAGGGTTAGTGT", "AGATGTGATTGGG", "AGGAAAGCAAGAC",
    "AGGGTTAGTGTAG", "AGTGTAGAGGGTT", "ATGTGATTGGGAG", "ATTGGGAGATGTG", "CACAAAAAGGGGA",
    "GAAGAAAGACAGG", "GAGGGTTAGTGTA", "GATTGGGAGATGT", "GGAGATGTGATTG", "GGGAGATGTGATT",
    "GGGTTAGTGTAGA", "GGTTAGTGTAGAG", "GTGTAGAGGGTTA", "GTTAGTGTAGAGG", "TAGAGGGTTAGTG",
    "TAGTGTAGAGGGT", "TGATTGGGAGATG", "TGGGAGATGTGAT", "TGTAGAGGGTTAG", "TGTGATTGGGAGA",
    "TTAGTGTAGAGGG", "TTGGGAGATGTGA",
]


def min_ordered_agreements(total_occurrences: int, num_buckets: int) -> int:
    """Exact minimum of sum_{j=1}^{num_buckets} x_j * (x_j - 1) over integers x_j >= 0
    with sum x_j = total_occurrences (attained at the balanced partition by discrete convexity).
    """
    q, r = divmod(total_occurrences, num_buckets)
    return r * (q + 1) * q + (num_buckets - r) * q * (q - 1)


def exact_plotkin_upper_bound(n: int, d: int, w: int) -> int:
    """Exact integer Plotkin upper bound on A_4^GC(n, d, w) (King 2003, Theorem 4).

    If a code of size M exists, total ordered coordinate agreements across all n columns
    are at most M * (M - 1) * (n - d), while the 2n GC symbol counts sum to M * w and
    the 2n AT symbol counts sum to M * (n - w), forcing at least
        min_ordered_agreements(M * w, 2 * n) + min_ordered_agreements(M * (n - w), 2 * n)
    ordered agreements. The least M >= 1 violating this inequality proves A_4^GC(n, d, w) <= M - 1
    (since deleting codewords from any larger code would yield a valid code of size M).
    """
    for m in range(1, 1000):
        lhs = min_ordered_agreements(m * w, 2 * n) + min_ordered_agreements(m * (n - w), 2 * n)
        rhs = m * (m - 1) * (n - d)
        if lhs > rhs:
            return m - 1
    raise ValueError(f"Plotkin bound did not trigger for ({n}, {d}, {w})")


def certify_king_upper_bound_13_8_6() -> tuple[int, dict]:
    """Certify A_4^GC(13, 8, 6) <= 767 via King (2003, Theorems 2 & 4) in exact integer arithmetic."""
    # Base cases at n = 10, d = 8 via exact discrete Plotkin infeasibility:
    ub = {}
    for w in (3, 4, 5, 6):
        ub[(10, w)] = exact_plotkin_upper_bound(10, 8, w)
    # Verify expected exact base values:
    assert ub[(10, 3)] == 8
    assert ub[(10, 4)] == 12
    assert ub[(10, 5)] == 16
    assert ub[(10, 6)] == 12

    # King (2003, Theorem 2) Johnson recursion:
    #   A_4^GC(n, d, w) <= floor(2*n * A_4^GC(n-1, d, w-1) / w)         [GC pigeonhole]
    #   A_4^GC(n, d, w) <= floor(2*n * A_4^GC(n-1, d, w)   / (n - w))   [AT pigeonhole]
    def johnson_step(n: int, w: int) -> int:
        b_gc = (2 * n * ub[(n - 1, w - 1)]) // w
        b_at = (2 * n * ub[(n - 1, w)]) // (n - w)
        return min(b_gc, b_at)

    for w in (4, 5, 6):
        ub[(11, w)] = johnson_step(11, w)
    for w in (5, 6):
        ub[(12, w)] = johnson_step(12, w)
    ub[(13, 6)] = johnson_step(13, 6)

    trace = {f"{n},{w}": val for (n, w), val in sorted(ub.items())}
    return ub[(13, 6)], trace


def generate_f78_orbit(rep: str) -> list[str]:
    """Generate the orbit of rep under F_78 = <i -> i + 1, i -> 4*i (mod 13)>."""
    orb = set()
    a = 1
    for _ in range(6):
        for b in range(13):
            out = [""] * 13
            for i in range(13):
                out[(a * i + b) % 13] = rep[i]
            orb.add("".join(out))
        a = (a * 4) % 13
    return sorted(orb)


def main() -> int:
    alphabet = {"A", "C", "G", "T"}
    gc_letters = {"C", "G"}

    # 1. Verify code format, alphabet, length, GC-weight, and distinctness
    m = len(WORDS)
    if m == 0:
        raise ValueError("empty code")
    for idx, word in enumerate(WORDS):
        if not isinstance(word, str) or len(word) != N:
            raise ValueError(f"word {idx} has invalid length: {word!r}")
        if not set(word) <= alphabet:
            raise ValueError(f"word {idx} has invalid alphabet: {word!r}")
        gc = sum(1 for ch in word if ch in gc_letters)
        if gc != W:
            raise ValueError(f"word {idx} has GC-weight {gc} != {W}: {word!r}")
    if len(set(WORDS)) != m:
        raise ValueError("duplicate codewords found")

    # 2. Verify Frobenius F_78 orbit decomposition of the 156-word core (structural sanity check)
    o1 = generate_f78_orbit(WORDS[0])
    o2 = generate_f78_orbit(WORDS[78])
    if len(o1) != 78 or len(o2) != 78 or WORDS[:78] != o1 or WORDS[78:156] != o2:
        raise ValueError("F_78 orbit decomposition check failed")

    # 3. Exhaustive exact pairwise Hamming distance verification over all C(m, 2) pairs
    dist_counts: Counter[int] = Counter()
    min_dist = N + 1
    pairs_checked = 0
    for i in range(m):
        wi = WORDS[i]
        for j in range(i + 1, m):
            wj = WORDS[j]
            dh = sum(1 for a, b in zip(wi, wj) if a != b)
            if dh < D:
                raise ValueError(f"pair ({i}, {j}) violates distance bound: d({wi}, {wj}) = {dh} < {D}")
            if dh < min_dist:
                min_dist = dh
            dist_counts[dh] += 1
            pairs_checked += 1
    expected_pairs = m * (m - 1) // 2
    if pairs_checked != expected_pairs:
        raise ValueError(f"checked {pairs_checked} != {expected_pairs} pairs")

    # 4. Exact integer King (2003) upper bound certification
    upper_bound, ub_trace = certify_king_upper_bound_13_8_6()
    if m > upper_bound:
        raise ValueError(f"lower bound {m} exceeds upper bound {upper_bound}")

    summary = {
        "table": TABLE,
        "n": N,
        "d": D,
        "w": W,
        "size": m,
        "min_distance": min_dist,
        "pairs_checked": pairs_checked,
        "distance_distribution": {str(k): v for k, v in sorted(dist_counts.items())},
        "upper_bound": upper_bound,
        "upper_bound_trace": ub_trace,
        "f78_orbit_reps": [WORDS[0], WORDS[78]],
        "words": WORDS,
    }
    print(json.dumps(summary))
    print(json.dumps({"interval": [str(m), str(upper_bound)]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
