import Mathlib

/-!
Formal statement of the biology problem `ell-graph-suppressors-moran-bd`:
Are all ℓ-graphs suppressors of selection for the Birth–death Moran process?
https://lefttosolve.com/biology/p/ell-graph-suppressors-moran-bd

Source: F. Alcalde Cuesta, P. González Sequeiros, and Á. Lozano Rojo,
"Suppressors of selection", PLoS ONE 12(7) (2017), e0180549, PMC5503266.

For every integer `n ≥ 2`, the ℓ-graph `ℓ_{2n+2}` has vertex set `A ∪ B ∪ {a, b}`
with `|A| = |B| = n`, where `A ∪ B` induces the complete graph `K_{2n}`, vertex `a`
is adjacent to every vertex of `A` and to `b`, and vertex `b` is adjacent to every
vertex of `B` and to `a`.

In the Birth–death (Bd) Moran process on a finite simple graph `G` with mutant fitness
`r > 0` and resident fitness `1`, at each step one individual `u` is chosen to reproduce
with probability proportional to its fitness, and its offspring replaces a uniformly
random neighbour `v` of `u`. The fixation-probability function `x : Finset V → ℝ` is
characterized by boundary values `x ∅ = 0`, `x Finset.univ = 1`, and harmonicity under
one step of the Birth–death transition operator. With uniform initialization
`Φ_G(r) = (1 / |V|) ∑_v x({v})`, the graph `G` is a suppressor of selection if
`Φ_G(r) < Φ_0(r) = (1 - r⁻¹) / (1 - r⁻¹ ^ |V|)` for all `r > 1`.

Written by @brightburrow.
-/

namespace Bio.ell_graph_suppressors_moran_bd

/-- The `2n + 2` vertices of the ℓ-graph `ℓ_{2n+2}`:
clique halves `A` (`inA`) and `B` (`inB`) of size `n`, and tips `a` (`tipA`) and `b` (`tipB`). -/
inductive EllVertex (n : ℕ) where
  | inA : Fin n → EllVertex n
  | inB : Fin n → EllVertex n
  | tipA : EllVertex n
  | tipB : EllVertex n
  deriving DecidableEq

/-- Explicit bijection `EllVertex n ≃ Fin n ⊕ Fin n ⊕ Bool`. -/
def ellVertexEquiv (n : ℕ) : EllVertex n ≃ Fin n ⊕ Fin n ⊕ Bool where
  toFun
    | .inA i => Sum.inl i
    | .inB j => Sum.inr (Sum.inl j)
    | .tipA  => Sum.inr (Sum.inr false)
    | .tipB  => Sum.inr (Sum.inr true)
  invFun
    | Sum.inl i              => .inA i
    | Sum.inr (Sum.inl j)    => .inB j
    | Sum.inr (Sum.inr false) => .tipA
    | Sum.inr (Sum.inr true)  => .tipB
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | j | b
    · rfl
    · rfl
    · cases b <;> rfl

instance (n : ℕ) : Fintype (EllVertex n) :=
  Fintype.ofEquiv _ (ellVertexEquiv n).symm

/-- Adjacency relation of the ℓ-graph `ℓ_{2n+2}`:
`A ∪ B` induces `K_{2n}`, `tipA` joins `A` and `tipB`, and `tipB` joins `B` and `tipA`. -/
def ellAdj (n : ℕ) : EllVertex n → EllVertex n → Prop
  | .inA i, .inA j => i ≠ j
  | .inA _, .inB _ => True
  | .inA _, .tipA  => True
  | .inA _, .tipB  => False
  | .inB _, .inA _ => True
  | .inB i, .inB j => i ≠ j
  | .inB _, .tipA  => False
  | .inB _, .tipB  => True
  | .tipA,  .inA _ => True
  | .tipA,  .inB _ => False
  | .tipA,  .tipA  => False
  | .tipA,  .tipB  => True
  | .tipB,  .inA _ => False
  | .tipB,  .inB _ => True
  | .tipB,  .tipA  => True
  | .tipB,  .tipB  => False

instance (n : ℕ) : DecidableRel (ellAdj n) := fun u v => by
  cases u <;> cases v <;> unfold ellAdj <;> infer_instance

/-- The undirected simple graph `ℓ_{2n+2}` on `EllVertex n`. -/
def ellGraph (n : ℕ) : SimpleGraph (EllVertex n) where
  Adj := ellAdj n
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp [ellAdj] at h ⊢
    all_goals exact Ne.symm h⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp [ellAdj] at h⟩

instance (n : ℕ) : DecidableRel (ellGraph n).Adj :=
  inferInstanceAs (DecidableRel (ellAdj n))

/-- Fitness of vertex `u` in mutant configuration `S`: `r` for mutants, `1` for residents. -/
def vertexFitness {V : Type*} [DecidableEq V] (r : ℝ) (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then r else 1

/-- Total population fitness `W(S) = ∑ u, vertexFitness r S u`. -/
def totalFitness {V : Type*} [Fintype V] [DecidableEq V] (r : ℝ) (S : Finset V) : ℝ :=
  ∑ u : V, vertexFitness r S u

/-- Mutant configuration after individual `u` reproduces and its offspring replaces `v`. -/
def replaceOffspring {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) : Finset V :=
  if u ∈ S then insert v S else S.erase v

/-- One-step Birth–death Moran transition operator on a finite simple graph `G`:
select a reproducing individual `u` with probability proportional to its fitness,
and replace a uniformly random neighbour `v ∈ N_G(u)` with `u`'s type. -/
noncomputable def moranStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  (totalFitness r S)⁻¹ *
    ∑ u : V, (vertexFitness r S u / (G.degree u : ℝ)) *
      ∑ v ∈ G.neighborFinset u, f (replaceOffspring S u v)

/-- `x : Finset V → ℝ` is the Birth–death Moran fixation-probability function on `G`
at mutant fitness `r`: boundary values `x ∅ = 0` and `x Finset.univ = 1`, and harmonic
under one step of the Birth–death Moran chain (`moranStep G r x S = x S` for all `S`). -/
def IsFixationProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (x : Finset V → ℝ) : Prop :=
  x ∅ = 0 ∧ x Finset.univ = 1 ∧ ∀ S : Finset V, moranStep G r x S = x S

/-- Uniform-initialization fixation probability `Φ_G(r) = (1 / |V|) ∑_{v ∈ V} x({v})`. -/
noncomputable def uniformFixProb {V : Type*} [Fintype V] (x : Finset V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v : V, x {v}

/-- Well-mixed Birth–death fixation probability on `N` vertices:
`Φ_0(r) = (1 - r⁻¹) / (1 - r⁻¹ ^ N)`. -/
noncomputable def wellMixedFixProb (N : ℕ) (r : ℝ) : ℝ :=
  (1 - r⁻¹) / (1 - r⁻¹ ^ N)

/-- Every ℓ-graph `ℓ_{2n+2}` (`n ≥ 2`) is a suppressor of selection for the Birth–death
Moran process: for every `n ≥ 2` and every `r > 1`, there exists a unique fixation-probability
function `x` on `ℓ_{2n+2}`, and its uniform-initialization fixation probability satisfies
`Φ_{ℓ_{2n+2}}(r) < Φ_0(r)`. -/
theorem statement :
    ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 1 < r →
      (∃! x : Finset (EllVertex n) → ℝ, IsFixationProb (ellGraph n) r x) ∧
      ∀ x : Finset (EllVertex n) → ℝ, IsFixationProb (ellGraph n) r x →
        uniformFixProb x < wellMixedFixProb (2 * n + 2) r := by
  sorry

end Bio.ell_graph_suppressors_moran_bd
