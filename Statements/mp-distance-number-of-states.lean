import Mathlib

/-!
Formal statement of the biology problem
`mp-distance-number-of-states`: How many states does an optimal character for
maximum parsimony distance need? (`k + 1` vs `2k`).
https://lefttosolve.com/biology/p/mp-distance-number-of-states

Source: M. Fischer, S. Kelk and S. Vazquez Alferez, "A strengthened bound on the
number of states required to characterize maximum parsimony distance",
arXiv:2506.09888 (2025/2026).

For two unrooted binary phylogenetic trees `T₁ = (G₁, leaf₁)` and `T₂ = (G₂, leaf₂)`
on a shared finite taxon set `X = Fin n` (`n ≥ 1`):
* A character is a map `χ : Fin n → ℕ` assigning states to the `n` taxa, using
  `numStates χ = (Finset.univ.image χ).card` distinct states. (Using `ℕ` as the
  codomain is without loss of generality since `Fin n` is finite.)
* An extension of `χ` to a tree `(G, leaf)` on vertex set `V` is a map `f : V → ℕ`
  with `f (leaf x) = χ x` for every `x : Fin n`. Its change count `edgeChanges G f`
  is the number of edges `{u, v}` of `G` with `f u ≠ f v`.
* By the Fitch–Hartigan theorem, the Fitch parsimony score `l_T(χ)` equals
  `parsimonyScore G leaf χ`, the minimum of `edgeChanges G f` over all extensions
  `f` of `χ`.
* The character `χ` is convex on `(G, leaf)` (`IsConvex G leaf χ`) if there is an
  extension `f : V → ℕ` taking values in `image χ` whose monochromatic fiber
  `{v | f v = c}` induces a connected subgraph of `G` for every `c ∈ image χ`
  (equivalently, the minimal subtrees spanning `χ⁻¹(c)` are pairwise vertex-disjoint,
  and `parsimonyScore G leaf χ + 1 = numStates χ`).
* The maximum parsimony distance `dMP G₁ leaf₁ G₂ leaf₂` is the supremum (maximum)
  of `|l_{T₁}(χ) - l_{T₂}(χ)|` over all characters `χ : Fin n → ℕ`.

Conjecture (Fischer–Kelk–Vazquez Alferez 2025/2026): for every pair of unrooted
binary phylogenetic trees `T₁, T₂` on `n ≥ 1` taxa, there exists a character `χ`
that attains `dMP`, is convex on `T₁` or on `T₂`, and uses at most `dMP + 1` states.
-/

namespace Bio.mp_distance_number_of_states

/-- An unrooted binary phylogenetic tree on `Fin n` (`n ≥ 1`): a finite tree `G`
on vertex type `V` together with an injection `leaf : Fin n ↪ V` identifying the
leaves (vertices of degree `≤ 1`, i.e., degree `1` when `n ≥ 2` and degree `0`
when `n = 1`), with every internal vertex having degree `3`. -/
def IsBinaryPhyloTree {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V) : Prop :=
  G.IsTree ∧
  (∀ v : V, v ∈ Set.range leaf ↔ G.degree v ≤ 1) ∧
  (∀ v : V, v ∉ Set.range leaf → G.degree v = 3)

/-- Number of edges `{u, v}` of `G` whose endpoints receive distinct labels under `f`. -/
def edgeChanges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : ℕ :=
  (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => decide (f u ≠ f v), by
    intro u v; simp [ne_comm]⟩ e)).card

/-- `f : V → ℕ` extends the leaf character `χ : Fin n → ℕ` along `leaf : Fin n ↪ V`. -/
def IsExtension {V : Type} {n : ℕ} (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ) : Prop :=
  ∀ x : Fin n, f (leaf x) = χ x

/-- The Fitch parsimony score `l_T(χ)`: minimum number of edge changes over all
vertex extensions of `χ` to `G`. -/
noncomputable def parsimonyScore {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V) (χ : Fin n → ℕ) : ℕ :=
  sInf {c : ℕ | ∃ f : V → ℕ, IsExtension leaf χ f ∧ edgeChanges G f = c}

/-- Number of distinct states taken by `χ : Fin n → ℕ`. -/
def numStates {n : ℕ} (χ : Fin n → ℕ) : ℕ :=
  (Finset.univ.image χ).card

/-- A character `χ` is convex on `(G, leaf)` if it admits an extension `f : V → ℕ`
taking values in `image χ` such that every state fiber `{v | f v = c}` (`c ∈ image χ`)
induces a connected subgraph of `G`. -/
def IsConvex {V : Type} {n : ℕ} (G : SimpleGraph V) (leaf : Fin n ↪ V) (χ : Fin n → ℕ) : Prop :=
  ∃ f : V → ℕ, IsExtension leaf χ f ∧
    (∀ v : V, f v ∈ Finset.univ.image χ) ∧
    ∀ c ∈ Finset.univ.image χ, (G.induce {v : V | f v = c}).Connected

/-- Maximum parsimony distance `d_MP(T₁, T₂) = max_χ |l_{T₁}(χ) - l_{T₂}(χ)|`. -/
noncomputable def dMP {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {n : ℕ} (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂) : ℕ :=
  sSup {k : ℕ | ∃ χ : Fin n → ℕ,
    Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) = k}

/-- **Sharp `k + 1` state bound (Fischer–Kelk–Vazquez Alferez Conjecture):**
for every pair of unrooted binary phylogenetic trees on `n ≥ 1` taxa, there exists
a character attaining `d_MP(T₁, T₂)` that is convex on `T₁` or `T₂` and uses at most
`d_MP(T₁, T₂) + 1` states. -/
theorem statement :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (V₁ : Type) [Fintype V₁] [DecidableEq V₁]
      (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁),
      IsBinaryPhyloTree G₁ leaf₁ →
    ∀ (V₂ : Type) [Fintype V₂] [DecidableEq V₂]
      (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂),
      IsBinaryPhyloTree G₂ leaf₂ →
    ∃ χ : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) =
        dMP G₁ leaf₁ G₂ leaf₂ ∧
      (IsConvex G₁ leaf₁ χ ∨ IsConvex G₂ leaf₂ χ) ∧
      numStates χ ≤ dMP G₁ leaf₁ G₂ leaf₂ + 1 := by
  sorry

end Bio.mp_distance_number_of_states
