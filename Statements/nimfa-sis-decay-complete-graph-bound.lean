import Mathlib

/-!
# NIMFA complete-graph decay bound, formal statement

Formal statement of `nimfa-sis-decay-complete-graph-bound`:
https://lefttosolve.com/biology/p/nimfa-sis-decay-complete-graph-bound

In the N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a finite
simple graph with symmetric `{0, 1}` adjacency matrix `A` (zero diagonal, curing rate
normalised to `1`, effective infection rate `τ ≥ 0`), the infection probabilities
`v t i` for `t ≥ 0` solve

  `v_i'(t) = -v_i(t) + τ * (1 - v_i(t)) * ∑ j, A i j * v_j(t)`

with mean infected fraction `y(t) = (∑ i, v t i) / n`. The threshold condition
`τ ≤ 1 / λ₁(A)` is stated in Rayleigh-quotient form:
`τ * (∑ i, x i * ∑ j, A i j * x j) ≤ ∑ i, x i * x i` for all `x : Fin n → ℝ`
(which also handles the empty graph without division by zero).

Persoons–Sensi–Prasse–Van Mieghem Conjecture 1 (Phys. Rev. E 109, 034308, 2024)
asserts that at or below threshold, from the all-infected state `v 0 i = 1`, every
graph decays at least as fast as the complete graph `K_n`, for which
`y(t) = 1 / (1 + t)`.

Note: the ODE is quantified only on `Set.Ici 0` (`t ≥ 0`) via `HasDerivWithinAt`,
since trajectories from `v 0 i = 1` blow up in finite negative time (e.g. `1 / (1 + t)`
on `K_n` blows up at `t = -1`). Adapts PR #76's Rayleigh-quotient statement to be
non-vacuous on all graphs.
-/

namespace Bio
namespace nimfa_sis_decay_complete_graph_bound

theorem statement :
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∀ i, A i i = 0) → (∀ i j, A i j = 0 ∨ A i j = 1) →
      ∀ τ : ℝ, 0 ≤ τ → (∀ x : Fin n → ℝ, τ * (∑ i, x i * ∑ j, A i j * x j) ≤ ∑ i, x i * x i) →
      ∀ v : ℝ → Fin n → ℝ,
        (∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => v s i)
          (-(v t i) + τ * (1 - v t i) * ∑ j, A i j * v t j) (Set.Ici 0) t) →
        (∀ i, v 0 i = 1) →
        ∀ t : ℝ, 0 ≤ t → (∑ i, v t i) / n ≤ 1 / (1 + t) := by
  sorry

end nimfa_sis_decay_complete_graph_bound
end Bio
