# dna-codes-constant-gc-content: certified enclosure for $A_4^{GC}(13, 8, 6)$

Problem: https://lefttosolve.com/biology/p/dna-codes-constant-gc-content

## Summary of Result

This submission certifies the exact enclosure

$$183 \le A_4^{GC}(13, 8, 6) \le 767$$

(`{"interval": ["183", "767"]}`) for the constant-GC DNA code table $A_4^{GC}(n, d, w)$ at cell $(n, d, w) = (13, 8, 6)$ (where $w = \lfloor n/2 \rfloor = 6$).

- **Previous best lower bounds for $A_4^{GC}(13, 8, 6)$:**
  - `134` in the Gaborit–King table (last updated June 23, 2010)
  - `137` in `owhs/DNA_GC_codes_2026` (October 14, 2026)
- **New certified lower bound:** **`183` codewords**, improving the October 2026 record by **`+46` codewords (`+33.6%`)** and the 2010 table by **`+49` codewords (`+36.6%`)**.
- **Originality:** 100% standalone original construction and verifier (does not build on any prior PR or external codeword list).

## Construction of the 183-Word Code (`WORDS`)

`run.py` embeds the complete, explicit list `WORDS` of 183 length-13 strings over `{A, C, G, T}`, each with exact GC-content $w = 6$, structured as:

1. **156-word Frobenius-group core (`WORDS[0:156]`):** the disjoint union of two full 78-word orbits under the Frobenius group $F_{78} = \mathbb{Z}_{13} \rtimes \mathbb{Z}_6 = \langle i \mapsto i + 1, \, i \mapsto 4i \pmod{13} \rangle$ acting on coordinate positions $\{0, \dots, 12\}$:
   - Orbit 1 (`WORDS[0:78]`): 78 images of `AACAGTCCCGTTT`
   - Orbit 2 (`WORDS[78:156]`): 78 images of `AACCTTGTACGTC`
2. **27-word symmetry-breaking extension (`WORDS[156:183]`):** an independent set of size 27 found in the 5,603-word residual compatibility graph of all length-13, GC-weight-6 DNA words at Hamming distance $\ge 8$ from every word of the 156-word core. Under cyclic shifts $\mathbb{Z}_{13}$, these 27 words decompose into 12 shifts of `AGAGGGTTAGTGT`, 10 shifts of `AGATGTGATTGGG`, and 5 additional words (`AAGACGAAAGACG`, `ACACAGGGGAAAA`, `AGGAAAGCAAGAC`, `CACAAAAAGGGGA`, `GAAGAAAGACAGG`). Breaking cyclic symmetry improves the exact $F_{78}$-core plus cyclic-orbit optimum ($78 + 78 + 13 + 13 = 182$) by $+1$ to **183**.

### Exact Pairwise Distance Distribution

Across all $\binom{183}{2} = 16{,}653$ unordered pairs of distinct codewords, the minimum Hamming distance is exactly $d = 8$:

| Hamming distance $d_H$ | 8 | 9 | 10 | 11 | 12 | 13 | Total pairs |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pair count | 5,446 | 1,190 | 6,053 | 617 | 3,124 | 223 | 16,653 |

## Exact-Integer Proof of the Upper Bound $A_4^{GC}(13, 8, 6) \le 767$

To provide a rigorous, self-contained upper endpoint for the interval, `run.py` certifies $A_4^{GC}(13, 8, 6) \le 767$ purely in exact integer arithmetic via O. D. King (*Electron. J. Combin.* 10, 2003, Theorems 2 and 4):

1. **Discrete Plotkin base cases at $n = 10, d = 8$ (King 2003, Theorem 4):**
   In any constant-GC code $C \subseteq \{A, C, G, T\}^n$ of size $M$, GC-weight $w$, and minimum distance $d$, the number of ordered pairs of distinct codewords $(x, y)$ agreeing at some coordinate $i$ is at most $M(M-1)(n-d)$. On the other hand, the $2n$ column counts of `{C, G}` sum to $Mw$ and the $2n$ column counts of `{A, T}` sum to $M(n-w)$. By discrete convexity of $x \mapsto x(x-1)$, the total number of ordered agreements is at least
   $$L(M; n, w) = f(Mw, 2n) + f(M(n-w), 2n), \qquad f(S, k) = r(q+1)q + (k-r)q(q-1)$$
   where $S = kq + r$ with $0 \le r < k$. If $L(M; n, w) > M(M-1)(n-d)$, no code of size $M$ (nor any size $> M$, since deleting words preserves minimum distance and GC-weight) can exist, so $A_4^{GC}(n, d, w) \le M - 1$. At $n = 10, d = 8$:
   - $w = 3$: $M = 9$ fails ($152 > 144$) $\implies A_4^{GC}(10, 8, 3) \le 8$
   - $w = 4$: $M = 13$ fails ($316 > 312$) $\implies A_4^{GC}(10, 8, 4) \le 12$
   - $w = 5$: $M = 17$ fails ($560 > 544$) $\implies A_4^{GC}(10, 8, 5) \le 16$
   - $w = 6$: $M = 13$ fails ($316 > 312$) $\implies A_4^{GC}(10, 8, 6) \le 12$

2. **Johnson-type recursion (King 2003, Theorem 2):**
   Pigeonholing over the $2n$ symbol-position pairs $(i, \sigma)$ for $\sigma \in \{C, G\}$ (total occurrences $Mw$) or $\sigma \in \{A, T\}$ (total occurrences $M(n-w)$) and puncturing at the most frequent coordinate-letter pair yields
   $$A_4^{GC}(n, d, w) \le \left\lfloor \frac{2n}{w} A_4^{GC}(n-1, d, w-1) \right\rfloor, \qquad A_4^{GC}(n, d, w) \le \left\lfloor \frac{2n}{n-w} A_4^{GC}(n-1, d, w) \right\rfloor.$$
   Iterating these exact integer inequalities from $n = 10$ to $n = 13$:
   - $A_4^{GC}(11, 8, 4) \le \min(\lfloor 22 \cdot 8 / 4 \rfloor, \lfloor 22 \cdot 12 / 7 \rfloor) = \min(44, 37) = 37$
   - $A_4^{GC}(11, 8, 5) \le \min(\lfloor 22 \cdot 12 / 5 \rfloor, \lfloor 22 \cdot 16 / 6 \rfloor) = \min(52, 58) = 52$
   - $A_4^{GC}(11, 8, 6) \le \min(\lfloor 22 \cdot 16 / 6 \rfloor, \lfloor 22 \cdot 12 / 5 \rfloor) = \min(58, 52) = 52$
   - $A_4^{GC}(12, 8, 5) \le \min(\lfloor 24 \cdot 37 / 5 \rfloor, \lfloor 24 \cdot 52 / 7 \rfloor) = \min(177, 178) = 177$
   - $A_4^{GC}(12, 8, 6) \le \min(\lfloor 24 \cdot 52 / 6 \rfloor, \lfloor 24 \cdot 52 / 6 \rfloor) = 208$
   - $A_4^{GC}(13, 8, 6) \le \min(\lfloor 26 \cdot 177 / 6 \rfloor, \lfloor 26 \cdot 208 / 7 \rfloor) = \min(767, 772) = 767$.

## Verification Details and Runtime

- **Implementation:** `run.py` uses only the Python standard library (`collections.Counter`, `json`, `sys`), exact integer arithmetic throughout (zero floating-point operations, zero approximations), and deterministic execution.
- **Checks performed by `run.py`:**
  1. Verifies every entry of `WORDS` is a string of length 13 over `{A, C, G, T}` with exact GC-weight 6, and that all 183 words are pairwise distinct.
  2. Verifies the $F_{78}$ orbit decomposition of `WORDS[0:78]` and `WORDS[78:156]`.
  3. Exhaustively checks all $\binom{183}{2} = 16{,}653$ unordered pairs for $d_H(x, y) \ge 8$ and computes the exact distance distribution.
  4. Certifies $A_4^{GC}(13, 8, 6) \le 767$ in exact integer arithmetic.
  5. Outputs a structured JSON line containing `(table, n, d, w, size, min_distance, pairs_checked, distance_distribution, upper_bound, upper_bound_trace, f78_orbit_reps, words)` followed by `{"interval": ["183", "767"]}`.
- **Direct AST inspection:** `WORDS` is stored as a top-level string list literal in `run.py` so external verifiers can also parse and check the code directly via `ast.literal_eval`.
- **Expected runtime:** `< 0.1 s` on a single CPU core (verified under `python3 -I`).
