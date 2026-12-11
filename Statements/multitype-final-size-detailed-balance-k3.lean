import Mathlib

/-!
Formal statement of the biology problem `multitype-final-size-detailed-balance-k3`:
Interior maximisers of the multitype SIR final size under detailed balance
(Bizzotto–Ball–Britton 2026, Conjecture 3.1, `k = 3`, `|A| = 3`).
https://lefttosolve.com/biology/p/multitype-final-size-detailed-balance-k3

Source: A. Bizzotto, F. Ball, and T. Britton,
"Bounds on R0 and final epidemic size when the next-generation matrix M is only partially known",
arXiv:2602.23885v2 (March 2026).

Types `j ∈ Fin 3` have positive population fractions `pi j > 0` (`∑ j, pi j = 1`),
positive row sums `r j > 0`, and a nonnegative mean-contact matrix `M : Fin 3 → Fin 3 → ℝ`
satisfying detailed balance `pi i * M i j = pi j * M j i` and row sums `∑ j, M i j = r i`.
The final attack fractions `tau : Fin 3 → ℝ` are the componentwise largest solution in `[0, 1]^3`
of `1 - tau j = exp (-(∑ i, pi i * tau i * M i j / pi j))`, with overall attack fraction
`taubar = ∑ j, pi j * tau j`.

Conjecture 3.1 (specialized to `k = 3`, `A = {0, 1, 2}`): if an admissible matrix `M` with
strictly positive entries (`∀ i j, 0 < M i j`, the relative interior of `M^{DB}_{pi, r}`)
maximises `taubar` over `M^{DB}_{pi, r}`, then:
- in the subcritical case `∀ i, r i ≤ 1`, no epidemic occurs (`∀ i, tau i = 0`, `taubar = 0 = tau*`);
- in the supercritical case `∃ i, 1 < r i` (where `A = {0, 1, 2}` is active),
  every `tau i > 0`, there is a constant `c > 0` with `1 / (1 - tau i) - r i = c` for all `i`,
  equation (11) of Theorem 3.5 has a unique positive solution `lam > 0`, and `taubar` equals
  the Theorem 3.5 upper bound `tau* = ∑ i, pi i * max (1 - lam / (1 + lam * r i)) 0`.

Written by @brightburrow.
Builds-on: #49, #82 (fixes the missing supercriticality split `∃ i, 1 < r i` when all `r i ≤ 1`).
-/

namespace Bio.multitype_final_size_detailed_balance_k3

/-- The admissible detailed-balance mixing matrices `M^{DB}_{pi, r}` for `k = 3` types:
nonnegative entries, detailed balance `pi i * M i j = pi j * M j i`, and row sums `r`. -/
def AdmissibleDB (pi r : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j : Fin 3, 0 ≤ M i j) ∧
  (∀ i j : Fin 3, pi i * M i j = pi j * M j i) ∧
  (∀ i : Fin 3, ∑ j : Fin 3, M i j = r i)

/-- The multitype SIR final-size equations (equation (3) of Bizzotto–Ball–Britton 2026). -/
def FinalSizeEq (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (tau : Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, 1 - tau j = Real.exp (-(∑ i : Fin 3, pi i * tau i * M i j / pi j))

/-- `tau` is the componentwise largest solution in `[0, 1]^3` of the final-size equations. -/
def IsFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (tau : Fin 3 → ℝ) : Prop :=
  (∀ j : Fin 3, 0 ≤ tau j ∧ tau j ≤ 1) ∧
  FinalSizeEq pi M tau ∧
  ∀ x : Fin 3 → ℝ, (∀ j : Fin 3, 0 ≤ x j ∧ x j ≤ 1) → FinalSizeEq pi M x →
    ∀ j : Fin 3, x j ≤ tau j

/-- Equation (11) of Theorem 3.5 of Bizzotto–Ball–Britton (2026) characterizing `λ* > 0`. -/
def TauStarEq (pi r : Fin 3 → ℝ) (lam : ℝ) : Prop :=
  (∑ i : Fin 3, pi i * max (Real.log ((1 + lam * r i) / lam)) 0) =
    ∑ i : Fin 3, r i * pi i * max (1 - lam / (1 + lam * r i)) 0

/-- Bizzotto–Ball–Britton (2026) Conjecture 3.1 for `k = 3`, `|A| = 3`:
for every positive simplex vector `pi`, every positive row-sum vector `r`, and every admissible
detailed-balance matrix `M`, the maximal final-size vector `tau` exists and is unique; and if
`M` is a strictly positive (interior) maximiser of `∑ j, pi j * tau j` over `AdmissibleDB pi r`,
then either all `r i ≤ 1` (in which case `tau = 0`), or `∃ i, 1 < r i` and every `tau i > 0`,
`1 / (1 - tau i) - r i = c` for a common constant `c > 0`, equation (11) has a unique positive
root `lam > 0`, and `∑ j, pi j * tau j` equals the Theorem 3.5 bound `tau*`. -/
theorem statement :
    ∀ (pi r : Fin 3 → ℝ), (∀ i, 0 < pi i) → (∑ i, pi i = 1) → (∀ i, 0 < r i) →
    ∀ M : Fin 3 → Fin 3 → ℝ, AdmissibleDB pi r M →
    (∃! tau : Fin 3 → ℝ, IsFinalSize pi M tau) ∧
    ∀ tau : Fin 3 → ℝ, IsFinalSize pi M tau →
      (∀ (M' : Fin 3 → Fin 3 → ℝ) (tau' : Fin 3 → ℝ),
        AdmissibleDB pi r M' → IsFinalSize pi M' tau' →
        (∑ j : Fin 3, pi j * tau' j) ≤ ∑ j : Fin 3, pi j * tau j) →
      (∀ i j : Fin 3, 0 < M i j) →
      ((∀ i : Fin 3, r i ≤ 1) → (∀ i : Fin 3, tau i = 0)) ∧
      ((∃ i : Fin 3, 1 < r i) →
        (∀ i : Fin 3, 0 < tau i) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ i : Fin 3, 1 / (1 - tau i) - r i = c) ∧
        (∃! lam : ℝ, 0 < lam ∧ TauStarEq pi r lam) ∧
        (∀ lam : ℝ, 0 < lam → TauStarEq pi r lam →
          (∑ j : Fin 3, pi j * tau j) =
            ∑ i : Fin 3, pi i * max (1 - lam / (1 + lam * r i)) 0)) := by
  sorry

end Bio.multitype_final_size_detailed_balance_k3
