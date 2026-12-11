import Mathlib
import Statements.«ell-graph-suppressors-moran-bd»

/-!
All-orders Lean 4 proof of `ell-graph-suppressors-moran-bd`:
Every ℓ-graph `ℓ_{2n+2}` (`n ≥ 2`) is a suppressor of selection for the Birth–death
Moran process for every mutant fitness `r > 1`.

Proof overview:
1. Discrete Maximum Principle on the raw `2^{2n+2}`-state Birth–death Moran chain on `ℓ_{2n+2}`,
   yielding existence and uniqueness of the fixation probability function `x` as well as a
   superharmonic / submartingale comparison principle.
2. Exact raw-to-count reduction for functions depending only on `(i, j, a, b) = (|S∩A|, |S∩B|, 1_{a∈S}, 1_{b∈S})`.
3. Cases `n = 2` (`ℓ_6`) and `n = 3` (`ℓ_8`): verified exact rational fixation vectors in `Y = r - 1 > 0`
   with strictly positive denominator and suppression-gap numerator coefficients.
4. All orders `n ≥ 4`: cubic submartingale barrier `H(S) = r^{-|S|} B(i, j, a, b)` (building on
   the cubic submartingale / hypergeometric-control construction of `mt211211-1`, desk notes
   #328 and #348), verified for all `n ≥ 4` and `r > 1` via the exact degree-4 hypergeometric
   basis identity and pure kernel-verified bivariate polynomial arithmetic in `X = n / 4 - 1 ≥ 0`,
   `Y = r - 1 > 0`.

Written by @brightburrow.
Builds-on: mt211211-1 (desk notes #328, #348).
-/

namespace Bio.ell_graph_suppressors_moran_bd

/-! ### Section 1: Graph combinatorics of `ℓ_{2n+2}` -/

lemma card_ellVertex (n : ℕ) : Fintype.card (EllVertex n) = 2 * n + 2 := by
  have h : Fintype.card (EllVertex n) = Fintype.card (Fin n ⊕ Fin n ⊕ Bool) :=
    Fintype.card_congr (ellVertexEquiv n)
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

lemma sum_ellVertex {α : Type*} [AddCommMonoid α] (n : ℕ) (f : EllVertex n → α) :
    (∑ u : EllVertex n, f u) =
      (∑ i : Fin n, f (.inA i)) + (∑ j : Fin n, f (.inB j)) + f .tipA + f .tipB := by
  rw [Fintype.sum_equiv (ellVertexEquiv n) f (fun x => f ((ellVertexEquiv n).symm x))
    (fun u => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, ellVertexEquiv, Equiv.coe_fn_symm_mk]
  abel

lemma degree_inA (n : ℕ) (i : Fin n) : (ellGraph n).degree (.inA i) = 2 * n := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  rw [show (Set.toFinset ((ellGraph n).neighborSet (.inA i))) =
      Finset.univ.filter (fun v => (ellGraph n).Adj (.inA i) v) by
    ext v; simp [SimpleGraph.mem_neighborSet]]
  rw [Finset.card_filter, sum_ellVertex]
  have hA : (∑ k : Fin n, if (ellGraph n).Adj (.inA i) (.inA k) then (1 : ℕ) else 0) = n - 1 := by
    have h1 : (∑ k : Fin n, if (ellGraph n).Adj (.inA i) (.inA k) then (1 : ℕ) else 0) =
        (Finset.univ.erase i).card := by
      rw [← Finset.card_filter]
      congr 1
      ext k
      rw [Finset.mem_filter, Finset.mem_erase]
      simp [ellGraph, ellAdj, ne_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hB : (∑ j : Fin n, if (ellGraph n).Adj (.inA i) (.inB j) then (1 : ℕ) else 0) = n := by
    simp [ellGraph, ellAdj]
  have htA : (if (ellGraph n).Adj (.inA i) .tipA then (1 : ℕ) else 0) = 1 := by
    simp [ellGraph, ellAdj]
  have htB : (if (ellGraph n).Adj (.inA i) .tipB then (1 : ℕ) else 0) = 0 := by
    simp [ellGraph, ellAdj]
  rw [hA, hB, htA, htB]
  have hpos : 0 < n := Fin.pos i
  omega

lemma degree_inB (n : ℕ) (j : Fin n) : (ellGraph n).degree (.inB j) = 2 * n := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  rw [show (Set.toFinset ((ellGraph n).neighborSet (.inB j))) =
      Finset.univ.filter (fun v => (ellGraph n).Adj (.inB j) v) by
    ext v; simp [SimpleGraph.mem_neighborSet]]
  rw [Finset.card_filter, sum_ellVertex]
  have hA : (∑ i : Fin n, if (ellGraph n).Adj (.inB j) (.inA i) then (1 : ℕ) else 0) = n := by
    simp [ellGraph, ellAdj]
  have hB : (∑ k : Fin n, if (ellGraph n).Adj (.inB j) (.inB k) then (1 : ℕ) else 0) = n - 1 := by
    have h1 : (∑ k : Fin n, if (ellGraph n).Adj (.inB j) (.inB k) then (1 : ℕ) else 0) =
        (Finset.univ.erase j).card := by
      rw [← Finset.card_filter]
      congr 1
      ext k
      rw [Finset.mem_filter, Finset.mem_erase]
      simp [ellGraph, ellAdj, ne_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have htA : (if (ellGraph n).Adj (.inB j) .tipA then (1 : ℕ) else 0) = 0 := by
    simp [ellGraph, ellAdj]
  have htB : (if (ellGraph n).Adj (.inB j) .tipB then (1 : ℕ) else 0) = 1 := by
    simp [ellGraph, ellAdj]
  rw [hA, hB, htA, htB]
  have hpos : 0 < n := Fin.pos j
  omega

lemma degree_tipA (n : ℕ) : (ellGraph n).degree .tipA = n + 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  rw [show (Set.toFinset ((ellGraph n).neighborSet .tipA)) =
      Finset.univ.filter (fun v => (ellGraph n).Adj .tipA v) by
    ext v; simp [SimpleGraph.mem_neighborSet]]
  rw [Finset.card_filter, sum_ellVertex]
  simp [ellGraph, ellAdj]

lemma degree_tipB (n : ℕ) : (ellGraph n).degree .tipB = n + 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  rw [show (Set.toFinset ((ellGraph n).neighborSet .tipB)) =
      Finset.univ.filter (fun v => (ellGraph n).Adj .tipB v) by
    ext v; simp [SimpleGraph.mem_neighborSet]]
  rw [Finset.card_filter, sum_ellVertex]
  simp [ellGraph, ellAdj]

lemma degree_pos (n : ℕ) (hn : 1 ≤ n) (u : EllVertex n) : 0 < (ellGraph n).degree u := by
  cases u with
  | inA i => rw [degree_inA]; omega
  | inB j => rw [degree_inB]; omega
  | tipA => rw [degree_tipA]; omega
  | tipB => rw [degree_tipB]; omega

/-- Every proper nonempty subset `S` of `EllVertex n` (`n ≥ 1`) has an edge crossing its cut. -/
lemma exists_boundary_edge (n : ℕ) (S : Finset (EllVertex n))
    (h0 : S.Nonempty) (h1 : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v ∉ S, (ellGraph n).Adj u v := by
  obtain ⟨u, hu⟩ := h0
  have hnotuniv : ∃ w : EllVertex n, w ∉ S := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨w, hw⟩ := hnotuniv
  have huw : u ≠ w := fun heq => hw (heq ▸ hu)
  by_cases hadj : (ellGraph n).Adj u w
  · exact ⟨u, hu, w, hw, hadj⟩
  · -- Any two distinct non-adjacent vertices in `ℓ_{2n+2}` share a common neighbor (`tipA` or `tipB`).
    have hmid : ∃ m : EllVertex n, (ellGraph n).Adj u m ∧ (ellGraph n).Adj m w := by
      cases u <;> cases w <;> simp only [ellGraph, ellAdj, ne_eq, not_not, not_true_eq_false,
        not_false_eq_true, EllVertex.inA.injEq, EllVertex.inB.injEq, reduceCtorEq] at hadj huw
      · exact False.elim (huw hadj)
      · exact ⟨.tipA, trivial, trivial⟩
      · exact False.elim (huw hadj)
      · exact ⟨.tipB, trivial, trivial⟩
      · exact ⟨.tipB, trivial, trivial⟩
      · exact ⟨.tipA, trivial, trivial⟩
    obtain ⟨m, hum, hmw⟩ := hmid
    by_cases hm : m ∈ S
    · exact ⟨m, hm, w, hw, hmw⟩
    · exact ⟨u, hu, m, hm, hum⟩

/-! ### Section 2: Basic properties of `moranStep` and Discrete Maximum Principle -/

lemma vertexFitness_pos {V : Type*} [DecidableEq V] (r : ℝ) (hr : 0 < r)
    (S : Finset V) (u : V) : 0 < vertexFitness r S u := by
  unfold vertexFitness
  split_ifs <;> linarith

lemma totalFitness_pos (n : ℕ) (r : ℝ) (hr : 0 < r) (S : Finset (EllVertex n)) :
    0 < totalFitness r S := by
  unfold totalFitness
  apply Finset.sum_pos
  · intro u _
    exact vertexFitness_pos r hr S u
  · exact ⟨.tipA, Finset.mem_univ _⟩

lemma moranStep_const (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (c : ℝ) (S : Finset (EllVertex n)) :
    moranStep (ellGraph n) r (fun _ => c) S = c := by
  unfold moranStep
  have hW : totalFitness r S ≠ 0 := ne_of_gt (totalFitness_pos n r hr S)
  have hsum :
      (∑ u : EllVertex n, (vertexFitness r S u / ((ellGraph n).degree u : ℝ)) *
        ∑ _v ∈ (ellGraph n).neighborFinset u, c) = totalFitness r S * c := by
    unfold totalFitness
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degree]
    have hdeg : ((ellGraph n).degree u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (degree_pos n hn u))
    field_simp [hdeg]
  rw [hsum]
  field_simp [hW]

lemma moranStep_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (f g : Finset V → ℝ) (S : Finset V) :
    moranStep G r (fun T => f T + g T) S = moranStep G r f S + moranStep G r g S := by
  unfold moranStep
  simp only [Finset.sum_add_distrib, mul_add]

lemma moranStep_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r c : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    moranStep G r (fun T => c * f T) S = c * moranStep G r f S := by
  unfold moranStep
  have h : ∀ u : V, (vertexFitness r S u / (G.degree u : ℝ)) *
      ∑ v ∈ G.neighborFinset u, c * f (replaceOffspring S u v) =
      c * ((vertexFitness r S u / (G.degree u : ℝ)) *
      ∑ v ∈ G.neighborFinset u, f (replaceOffspring S u v)) := by
    intro u; rw [← Finset.mul_sum]; ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

lemma moranStep_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (f g : Finset V → ℝ) (S : Finset V) :
    moranStep G r (fun T => f T - g T) S = moranStep G r f S - moranStep G r g S := by
  have h : (fun T => f T - g T) = (fun T => f T + (-1 : ℝ) * g T) := by
    funext T; ring
  rw [h, moranStep_add, moranStep_smul]
  ring

lemma moranStep_empty (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (f : Finset (EllVertex n) → ℝ) :
    moranStep (ellGraph n) r f ∅ = f ∅ := by
  have h : ∀ u v : EllVertex n, replaceOffspring (∅ : Finset (EllVertex n)) u v = ∅ := by
    intro u v
    simp [replaceOffspring]
  simpa [moranStep, h] using moranStep_const n hn r hr (f ∅) ∅

lemma moranStep_univ (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (f : Finset (EllVertex n) → ℝ) :
    moranStep (ellGraph n) r f Finset.univ = f Finset.univ := by
  have h : ∀ u v : EllVertex n, replaceOffspring (Finset.univ : Finset (EllVertex n)) u v = Finset.univ := by
    intro u v
    simp [replaceOffspring]
  simpa [moranStep, h] using moranStep_const n hn r hr (f Finset.univ) Finset.univ

/-- Discrete Maximum Principle on the raw `2^{2n+2}`-state Birth–death Moran chain:
any superharmonic function with nonnegative boundary values at `∅` and `univ` is nonnegative everywhere. -/
lemma superharmonic_nonneg (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (g : Finset (EllVertex n) → ℝ)
    (h0 : 0 ≤ g ∅) (h1 : 0 ≤ g Finset.univ)
    (hsup : ∀ S : Finset (EllVertex n), S ≠ ∅ → S ≠ Finset.univ →
      moranStep (ellGraph n) r g S ≤ g S) :
    ∀ S : Finset (EllVertex n), 0 ≤ g S := by
  have huniv : (Finset.univ : Finset (Finset (EllVertex n))).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S_min, _, hmin⟩ := Finset.exists_min_image Finset.univ g huniv
  set m := g S_min
  by_contra hneg
  push Not at hneg
  obtain ⟨S_neg, hSneg⟩ := hneg
  have hm_neg : m < 0 := lt_of_le_of_lt (hmin S_neg (Finset.mem_univ _)) hSneg
  let M := (Finset.univ : Finset (Finset (EllVertex n))).filter (fun S => g S = m)
  have hM : M.Nonempty := ⟨S_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨S₀, hS₀M, hS₀card⟩ := Finset.exists_min_image M Finset.card hM
  have hgS₀ : g S₀ = m := (Finset.mem_filter.mp hS₀M).2
  have hS₀_ne_empty : S₀ ≠ ∅ := by
    intro heq; rw [heq] at hgS₀; linarith
  have hS₀_ne_univ : S₀ ≠ Finset.univ := by
    intro heq; rw [heq] at hgS₀; linarith
  obtain ⟨u₀, hu₀, v₀, hv₀, hadj⟩ :=
    exists_boundary_edge n S₀ (Finset.nonempty_iff_ne_empty.mpr hS₀_ne_empty) hS₀_ne_univ
  have hadj_sym : (ellGraph n).Adj v₀ u₀ := SimpleGraph.Adj.symm hadj
  have hu₀_mem_nb : u₀ ∈ (ellGraph n).neighborFinset v₀ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_sym
  have hstep_card : (S₀.erase u₀).card < S₀.card := Finset.card_erase_lt_of_mem hu₀
  have hgt : m < g (S₀.erase u₀) := by
    have hle : m ≤ g (S₀.erase u₀) := hmin _ (Finset.mem_univ _)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hmem : S₀.erase u₀ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      have := hS₀card (S₀.erase u₀) hmem
      omega
  have hstrict : m < moranStep (ellGraph n) r g S₀ := by
    rw [← moranStep_const n hn r hr m S₀]
    unfold moranStep
    have hW_pos : 0 < (totalFitness r S₀)⁻¹ := inv_pos.mpr (totalFitness_pos n r hr S₀)
    apply mul_lt_mul_of_pos_left _ hW_pos
    apply Finset.sum_lt_sum
    · intro u _
      have hw_nonneg : 0 ≤ vertexFitness r S₀ u / ((ellGraph n).degree u : ℝ) := by
        apply div_nonneg (le_of_lt (vertexFitness_pos r hr S₀ u))
        exact Nat.cast_nonneg _
      apply mul_le_mul_of_nonneg_left _ hw_nonneg
      apply Finset.sum_le_sum
      intro v _
      exact hmin _ (Finset.mem_univ _)
    · refine ⟨v₀, Finset.mem_univ _, ?_⟩
      have hw_pos : 0 < vertexFitness r S₀ v₀ / ((ellGraph n).degree v₀ : ℝ) := by
        apply div_pos (vertexFitness_pos r hr S₀ v₀)
        exact Nat.cast_pos.mpr (degree_pos n hn v₀)
      apply mul_lt_mul_of_pos_left _ hw_pos
      apply Finset.sum_lt_sum
      · intro v _
        exact hmin _ (Finset.mem_univ _)
      · refine ⟨u₀, hu₀_mem_nb, ?_⟩
        simpa [replaceOffspring, hv₀] using hgt
  have hle_sup := hsup S₀ hS₀_ne_empty hS₀_ne_univ
  linarith

/-! ### Section 3: Existence and uniqueness of `IsFixationProb` on `ℓ_{2n+2}` -/

lemma isFixationProb_unique (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (x y : Finset (EllVertex n) → ℝ)
    (hx : IsFixationProb (ellGraph n) r x) (hy : IsFixationProb (ellGraph n) r y) :
    x = y := by
  funext S
  have h1 : ∀ T, 0 ≤ x T - y T :=
    superharmonic_nonneg n hn r hr (fun T => x T - y T)
      (by rw [hx.1, hy.1]; norm_num)
      (by rw [hx.2.1, hy.2.1]; norm_num)
      (fun T _ _ => by rw [moranStep_sub, hx.2.2 T, hy.2.2 T])
  have h2 : ∀ T, 0 ≤ y T - x T :=
    superharmonic_nonneg n hn r hr (fun T => y T - x T)
      (by rw [hx.1, hy.1]; norm_num)
      (by rw [hx.2.1, hy.2.1]; norm_num)
      (fun T _ _ => by rw [moranStep_sub, hx.2.2 T, hy.2.2 T])
  linarith [h1 S, h2 S]

/-- Transient mutant configurations of `ℓ_{2n+2}` (neither `∅` nor `univ`). -/
abbrev EllTransient (n : ℕ) :=
  { S : Finset (EllVertex n) // S ≠ ∅ ∧ S ≠ Finset.univ }

def extendZero {n : ℕ} (f : EllTransient n → ℝ) (S : Finset (EllVertex n)) : ℝ :=
  if h : S ≠ ∅ ∧ S ≠ Finset.univ then f ⟨S, h⟩ else 0

lemma extendZero_add {n : ℕ} (f g : EllTransient n → ℝ) :
    extendZero (f + g) = fun S => extendZero f S + extendZero g S := by
  funext S; unfold extendZero; split_ifs <;> simp

lemma extendZero_smul {n : ℕ} (c : ℝ) (f : EllTransient n → ℝ) :
    extendZero (c • f) = fun S => c * extendZero f S := by
  funext S; unfold extendZero; split_ifs <;> simp

lemma existsUnique_isFixationProb (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃! x : Finset (EllVertex n) → ℝ, IsFixationProb (ellGraph n) r x := by
  -- Define the linear operator `T f S = f S - moranStep (extendZero f) S` on transient states.
  let T : (EllTransient n → ℝ) →ₗ[ℝ] (EllTransient n → ℝ) :=
    { toFun := fun f S => f S - moranStep (ellGraph n) r (extendZero f) S.1
      map_add' := fun f g => by
        funext S
        simp only [Pi.add_apply, extendZero_add, moranStep_add]
        ring
      map_smul' := fun c f => by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendZero_smul, moranStep_smul]
        ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hharm : ∀ S : Finset (EllVertex n),
        moranStep (ellGraph n) r (extendZero f) S = extendZero f S := by
      intro S
      by_cases h0 : S = ∅
      · rw [h0, moranStep_empty n hn r hr]
      · by_cases h1 : S = Finset.univ
        · rw [h1, moranStep_univ n hn r hr]
        · have hS := congr_fun hf ⟨S, h0, h1⟩
          change f ⟨S, h0, h1⟩ - moranStep (ellGraph n) r (extendZero f) S = 0 at hS
          have hex : extendZero f S = f ⟨S, h0, h1⟩ := by simp [extendZero, h0, h1]
          linarith
    have hpos : ∀ S, 0 ≤ extendZero f S :=
      superharmonic_nonneg n hn r hr (extendZero f)
        (by simp [extendZero]) (by simp [extendZero])
        (fun S _ _ => le_of_eq (hharm S))
    have hneg : ∀ S, 0 ≤ (-1 : ℝ) * extendZero f S :=
      superharmonic_nonneg n hn r hr (fun S => (-1 : ℝ) * extendZero f S)
        (by simp [extendZero]) (by simp [extendZero])
        (fun S _ _ => by rw [moranStep_smul, hharm S])
    funext ⟨S, h0, h1⟩
    simp only [Pi.zero_apply]
    have hex : extendZero f S = f ⟨S, h0, h1⟩ := by simp [extendZero, h0, h1]
    linarith [hpos S, hneg S]
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let indUniv : Finset (EllVertex n) → ℝ := fun S => if S = Finset.univ then 1 else 0
  let b : EllTransient n → ℝ := fun S => moranStep (ellGraph n) r indUniv S.1
  obtain ⟨f, hf⟩ := hT_surj b
  let x : Finset (EllVertex n) → ℝ := fun S => extendZero f S + indUniv S
  have hne : (∅ : Finset (EllVertex n)) ≠ Finset.univ := by
    intro heq
    have hmem : (EllVertex.tipA : EllVertex n) ∈ (∅ : Finset (EllVertex n)) := by
      rw [heq]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ hmem
  refine ⟨x, ⟨?_, ?_, ?_⟩, fun y hy => isFixationProb_unique n hn r hr y x hy ⟨?_, ?_, ?_⟩⟩
  · simp [x, extendZero, indUniv, hne]
  · simp [x, extendZero, indUniv]
  · intro S
    by_cases h0 : S = ∅
    · rw [h0, moranStep_empty n hn r hr]
    · by_cases h1 : S = Finset.univ
      · rw [h1, moranStep_univ n hn r hr]
      · have hfb := congr_fun hf ⟨S, h0, h1⟩
        change f ⟨S, h0, h1⟩ - moranStep (ellGraph n) r (extendZero f) S =
          moranStep (ellGraph n) r indUniv S at hfb
        have hstep : moranStep (ellGraph n) r x S =
            moranStep (ellGraph n) r (extendZero f) S + moranStep (ellGraph n) r indUniv S :=
          moranStep_add (ellGraph n) r (extendZero f) indUniv S
        have hxS : x S = f ⟨S, h0, h1⟩ := by simp [x, extendZero, indUniv, h0, h1]
        linarith
  · simp [x, extendZero, indUniv, hne]
  · simp [x, extendZero, indUniv]
  · intro S
    by_cases h0 : S = ∅
    · rw [h0, moranStep_empty n hn r hr]
    · by_cases h1 : S = Finset.univ
      · rw [h1, moranStep_univ n hn r hr]
      · have hfb := congr_fun hf ⟨S, h0, h1⟩
        change f ⟨S, h0, h1⟩ - moranStep (ellGraph n) r (extendZero f) S =
          moranStep (ellGraph n) r indUniv S at hfb
        have hstep : moranStep (ellGraph n) r x S =
            moranStep (ellGraph n) r (extendZero f) S + moranStep (ellGraph n) r indUniv S :=
          moranStep_add (ellGraph n) r (extendZero f) indUniv S
        have hxS : x S = f ⟨S, h0, h1⟩ := by simp [x, extendZero, indUniv, h0, h1]
        linarith

/-! ### Section 4: Count coordinates and exact raw-to-count drift identity -/

def cntA {n : ℕ} (S : Finset (EllVertex n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∈ S)).card

def cntB {n : ℕ} (S : Finset (EllVertex n)) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∈ S)).card

def hasTipA {n : ℕ} (S : Finset (EllVertex n)) : ℕ :=
  if EllVertex.tipA ∈ S then 1 else 0

def hasTipB {n : ℕ} (S : Finset (EllVertex n)) : ℕ :=
  if EllVertex.tipB ∈ S then 1 else 0

lemma cntA_le {n : ℕ} (S : Finset (EllVertex n)) : cntA S ≤ n := by
  unfold cntA
  calc (Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∈ S)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma cntB_le {n : ℕ} (S : Finset (EllVertex n)) : cntB S ≤ n := by
  unfold cntB
  calc (Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∈ S)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma hasTipA_le {n : ℕ} (S : Finset (EllVertex n)) : hasTipA S ≤ 1 := by
  unfold hasTipA; split_ifs <;> omega

lemma hasTipB_le {n : ℕ} (S : Finset (EllVertex n)) : hasTipB S ≤ 1 := by
  unfold hasTipB; split_ifs <;> omega

lemma card_eq_sum_counts {n : ℕ} (S : Finset (EllVertex n)) :
    S.card = cntA S + cntB S + hasTipA S + hasTipB S := by
  have h1 : S.card = ∑ u : EllVertex n, if u ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp
  rw [h1, sum_ellVertex]
  simp only [cntA, cntB, hasTipA, hasTipB, Finset.card_filter]

lemma cntA_notMem {n : ℕ} (S : Finset (EllVertex n)) :
    (Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∉ S)).card = n - cntA S := by
  have hunion : Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∈ S) ∪
      Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∉ S) = Finset.univ := by
    ext i; simp [em]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∈ S))
      (Finset.univ.filter (fun i : Fin n => EllVertex.inA i ∉ S)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  unfold cntA
  omega

lemma cntB_notMem {n : ℕ} (S : Finset (EllVertex n)) :
    (Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∉ S)).card = n - cntB S := by
  have hunion : Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∈ S) ∪
      Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∉ S) = Finset.univ := by
    ext j; simp [em]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∈ S))
      (Finset.univ.filter (fun j : Fin n => EllVertex.inB j ∉ S)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  unfold cntB
  omega

lemma cntA_insert_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) (hi : EllVertex.inA i ∉ S) :
    cntA (insert (.inA i) S) = cntA S + 1 := by
  unfold cntA
  have hset : Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ insert (.inA i) S) =
      insert i (Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ S)) := by
    ext k; simp
  rw [hset, Finset.card_insert_of_notMem]
  simp [hi]

lemma cntB_insert_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    cntB (insert (.inA i) S) = cntB S := by
  unfold cntB; congr 1; ext j; simp

lemma hasTipA_insert_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    hasTipA (insert (.inA i) S) = hasTipA S := by
  simp [hasTipA]

lemma hasTipB_insert_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    hasTipB (insert (.inA i) S) = hasTipB S := by
  simp [hasTipB]

lemma cntA_erase_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) (hi : EllVertex.inA i ∈ S) :
    cntA (S.erase (.inA i)) = cntA S - 1 := by
  unfold cntA
  have hset : Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ S.erase (.inA i)) =
      (Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ S)).erase i := by
    ext k; simp
  rw [hset, Finset.card_erase_of_mem]
  simp [hi]

lemma cntB_erase_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    cntB (S.erase (.inA i)) = cntB S := by
  unfold cntB; congr 1; ext j; simp

lemma hasTipA_erase_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    hasTipA (S.erase (.inA i)) = hasTipA S := by
  simp [hasTipA]

lemma hasTipB_erase_inA {n : ℕ} (S : Finset (EllVertex n)) (i : Fin n) :
    hasTipB (S.erase (.inA i)) = hasTipB S := by
  simp [hasTipB]

lemma cntB_insert_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) (hj : EllVertex.inB j ∉ S) :
    cntB (insert (.inB j) S) = cntB S + 1 := by
  unfold cntB
  have hset : Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ insert (.inB j) S) =
      insert j (Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ S)) := by
    ext k; simp
  rw [hset, Finset.card_insert_of_notMem]
  simp [hj]

lemma cntA_insert_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    cntA (insert (.inB j) S) = cntA S := by
  unfold cntA; congr 1; ext i; simp

lemma hasTipA_insert_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    hasTipA (insert (.inB j) S) = hasTipA S := by
  simp [hasTipA]

lemma hasTipB_insert_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    hasTipB (insert (.inB j) S) = hasTipB S := by
  simp [hasTipB]

lemma cntB_erase_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) (hj : EllVertex.inB j ∈ S) :
    cntB (S.erase (.inB j)) = cntB S - 1 := by
  unfold cntB
  have hset : Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ S.erase (.inB j)) =
      (Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ S)).erase j := by
    ext k; simp
  rw [hset, Finset.card_erase_of_mem]
  simp [hj]

lemma cntA_erase_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    cntA (S.erase (.inB j)) = cntA S := by
  unfold cntA; congr 1; ext i; simp

lemma hasTipA_erase_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    hasTipA (S.erase (.inB j)) = hasTipA S := by
  simp [hasTipA]

lemma hasTipB_erase_inB {n : ℕ} (S : Finset (EllVertex n)) (j : Fin n) :
    hasTipB (S.erase (.inB j)) = hasTipB S := by
  simp [hasTipB]

lemma counts_insert_tipA {n : ℕ} (S : Finset (EllVertex n)) (ha : EllVertex.tipA ∉ S) :
    cntA (insert .tipA S) = cntA S ∧ cntB (insert .tipA S) = cntB S ∧
    hasTipA (insert .tipA S) = hasTipA S + 1 ∧ hasTipB (insert .tipA S) = hasTipB S := by
  refine ⟨by unfold cntA; congr 1; ext i; simp,
          by unfold cntB; congr 1; ext j; simp,
          by simp [hasTipA, ha],
          by simp [hasTipB]⟩

lemma counts_erase_tipA {n : ℕ} (S : Finset (EllVertex n)) (ha : EllVertex.tipA ∈ S) :
    cntA (S.erase .tipA) = cntA S ∧ cntB (S.erase .tipA) = cntB S ∧
    hasTipA (S.erase .tipA) = hasTipA S - 1 ∧ hasTipB (S.erase .tipA) = hasTipB S := by
  refine ⟨by unfold cntA; congr 1; ext i; simp,
          by unfold cntB; congr 1; ext j; simp,
          by simp [hasTipA, ha],
          by simp [hasTipB]⟩

lemma counts_insert_tipB {n : ℕ} (S : Finset (EllVertex n)) (hb : EllVertex.tipB ∉ S) :
    cntA (insert .tipB S) = cntA S ∧ cntB (insert .tipB S) = cntB S ∧
    hasTipA (insert .tipB S) = hasTipA S ∧ hasTipB (insert .tipB S) = hasTipB S + 1 := by
  refine ⟨by unfold cntA; congr 1; ext i; simp,
          by unfold cntB; congr 1; ext j; simp,
          by simp [hasTipA],
          by simp [hasTipB, hb]⟩

lemma counts_erase_tipB {n : ℕ} (S : Finset (EllVertex n)) (hb : EllVertex.tipB ∈ S) :
    cntA (S.erase .tipB) = cntA S ∧ cntB (S.erase .tipB) = cntB S ∧
    hasTipA (S.erase .tipB) = hasTipA S ∧ hasTipB (S.erase .tipB) = hasTipB S - 1 := by
  refine ⟨by unfold cntA; congr 1; ext i; simp,
          by unfold cntB; congr 1; ext j; simp,
          by simp [hasTipA],
          by simp [hasTipB, hb]⟩

lemma counts_empty (n : ℕ) :
    cntA (∅ : Finset (EllVertex n)) = 0 ∧ cntB (∅ : Finset (EllVertex n)) = 0 ∧
    hasTipA (∅ : Finset (EllVertex n)) = 0 ∧ hasTipB (∅ : Finset (EllVertex n)) = 0 := by
  simp [cntA, cntB, hasTipA, hasTipB]

lemma counts_univ (n : ℕ) :
    cntA (Finset.univ : Finset (EllVertex n)) = n ∧ cntB (Finset.univ : Finset (EllVertex n)) = n ∧
    hasTipA (Finset.univ : Finset (EllVertex n)) = 1 ∧ hasTipB (Finset.univ : Finset (EllVertex n)) = 1 := by
  simp [cntA, cntB, hasTipA, hasTipB]

lemma counts_singleton_inA (n : ℕ) (i : Fin n) :
    cntA ({EllVertex.inA i} : Finset (EllVertex n)) = 1 ∧
    cntB ({EllVertex.inA i} : Finset (EllVertex n)) = 0 ∧
    hasTipA ({EllVertex.inA i} : Finset (EllVertex n)) = 0 ∧
    hasTipB ({EllVertex.inA i} : Finset (EllVertex n)) = 0 := by
  refine ⟨?_, by simp [cntB], by simp [hasTipA], by simp [hasTipB]⟩
  unfold cntA
  have : Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ ({EllVertex.inA i} : Finset _)) = {i} := by
    ext k; simp
  rw [this, Finset.card_singleton]

lemma counts_singleton_inB (n : ℕ) (j : Fin n) :
    cntA ({EllVertex.inB j} : Finset (EllVertex n)) = 0 ∧
    cntB ({EllVertex.inB j} : Finset (EllVertex n)) = 1 ∧
    hasTipA ({EllVertex.inB j} : Finset (EllVertex n)) = 0 ∧
    hasTipB ({EllVertex.inB j} : Finset (EllVertex n)) = 0 := by
  refine ⟨by simp [cntA], ?_, by simp [hasTipA], by simp [hasTipB]⟩
  unfold cntB
  have : Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ ({EllVertex.inB j} : Finset _)) = {j} := by
    ext k; simp
  rw [this, Finset.card_singleton]

lemma counts_singleton_tipA (n : ℕ) :
    cntA ({EllVertex.tipA} : Finset (EllVertex n)) = 0 ∧
    cntB ({EllVertex.tipA} : Finset (EllVertex n)) = 0 ∧
    hasTipA ({EllVertex.tipA} : Finset (EllVertex n)) = 1 ∧
    hasTipB ({EllVertex.tipA} : Finset (EllVertex n)) = 0 := by
  simp [cntA, cntB, hasTipA, hasTipB]

lemma counts_singleton_tipB (n : ℕ) :
    cntA ({EllVertex.tipB} : Finset (EllVertex n)) = 0 ∧
    cntB ({EllVertex.tipB} : Finset (EllVertex n)) = 0 ∧
    hasTipA ({EllVertex.tipB} : Finset (EllVertex n)) = 0 ∧
    hasTipB ({EllVertex.tipB} : Finset (EllVertex n)) = 1 := by
  simp [cntA, cntB, hasTipA, hasTipB]

/-- Unnormalized one-step drift `W(S) * (moranStep f S - f S)`. -/
noncomputable def rawDrift (n : ℕ) (r : ℝ) (f : Finset (EllVertex n) → ℝ)
    (S : Finset (EllVertex n)) : ℝ :=
  ∑ u : EllVertex n, (vertexFitness r S u / ((ellGraph n).degree u : ℝ)) *
    ∑ v ∈ (ellGraph n).neighborFinset u, (f (replaceOffspring S u v) - f S)

lemma moranStep_sub_self (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (f : Finset (EllVertex n) → ℝ) (S : Finset (EllVertex n)) :
    moranStep (ellGraph n) r f S - f S = (totalFitness r S)⁻¹ * rawDrift n r f S := by
  have hc := moranStep_const n hn r hr (f S) S
  conv_lhs => rw [← hc]
  rw [← moranStep_sub]
  rfl

/-- Symmetry-reduced scaled drift `2n(n+1) * rawDrift` for a count-dependent function `g(i,j,a,b)`. -/
def countDrift (n : ℕ) (r : ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℝ) (i j a b : ℕ) : ℝ :=
  let gA : ℝ := ((n - i : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a)
  let lA : ℝ := (i : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - a : ℕ) : ℝ))
  let gB : ℝ := ((n - j : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * b)
  let lB : ℝ := (j : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - b : ℕ) : ℝ))
  let ga : ℝ := ((1 - a : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + (2 * n : ℕ) * b)
  let la : ℝ := (a : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - b : ℕ) : ℝ))
  let gb : ℝ := ((1 - b : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a)
  let lb : ℝ := (b : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - a : ℕ) : ℝ))
  r * gA * (g (i + 1) j a b - g i j a b) + lA * (g (i - 1) j a b - g i j a b) +
  r * gB * (g i (j + 1) a b - g i j a b) + lB * (g i (j - 1) a b - g i j a b) +
  r * ga * (g i j (a + 1) b - g i j a b) + la * (g i j (a - 1) b - g i j a b) +
  r * gb * (g i j a (b + 1) - g i j a b) + lb * (g i j a (b - 1) - g i j a b)

/-- Edge-weight multiplier `2n(n+1) / deg(u)`: equals `n+1` on `A ∪ B` and `2n` on `{tipA, tipB}`. -/
def edgeMult (n : ℕ) : EllVertex n → ℝ
  | .inA _ => (n + 1 : ℕ)
  | .inB _ => (n + 1 : ℕ)
  | .tipA  => (2 * n : ℕ)
  | .tipB  => (2 * n : ℕ)

lemma mul_inv_degree_eq_edgeMult (n : ℕ) (hn : 1 ≤ n) (u : EllVertex n) :
    (2 * n * (n + 1) : ℝ) / ((ellGraph n).degree u : ℝ) = edgeMult n u := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  cases u with
  | inA i => rw [degree_inA]; simp [edgeMult]; field_simp [hn0]
  | inB j => rw [degree_inB]; simp [edgeMult]; field_simp [hn0]
  | tipA  => rw [degree_tipA]; simp [edgeMult]; field_simp [hn1]
  | tipB  => rw [degree_tipB]; simp [edgeMult]; field_simp [hn1]

/-- Exact raw-to-count drift identity for any count-dependent function `S ↦ g (cntA S) (cntB S) (hasTipA S) (hasTipB S)`. -/
lemma rawDrift_eq_countDrift (n : ℕ) (hn : 1 ≤ n) (r : ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℝ) (S : Finset (EllVertex n)) :
    (2 * n * (n + 1) : ℝ) * rawDrift n r (fun T => g (cntA T) (cntB T) (hasTipA T) (hasTipB T)) S =
      countDrift n r g (cntA S) (cntB S) (hasTipA S) (hasTipB S) := by
  let f : Finset (EllVertex n) → ℝ := fun T => g (cntA T) (cntB T) (hasTipA T) (hasTipB T)
  change (2 * n * (n + 1) : ℝ) * rawDrift n r f S = _
  unfold rawDrift
  rw [Finset.mul_sum]
  have hterm : ∀ u : EllVertex n,
      (2 * n * (n + 1) : ℝ) * ((vertexFitness r S u / ((ellGraph n).degree u : ℝ)) *
        ∑ v ∈ (ellGraph n).neighborFinset u, (f (replaceOffspring S u v) - f S)) =
      ∑ v : EllVertex n, if (ellGraph n).Adj u v then
        vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u v) - f S) else 0 := by
    intro u
    rw [show (2 * n * (n + 1) : ℝ) * ((vertexFitness r S u / ((ellGraph n).degree u : ℝ)) *
        ∑ v ∈ (ellGraph n).neighborFinset u, (f (replaceOffspring S u v) - f S)) =
        (vertexFitness r S u * ((2 * n * (n + 1) : ℝ) / ((ellGraph n).degree u : ℝ))) *
        ∑ v ∈ (ellGraph n).neighborFinset u, (f (replaceOffspring S u v) - f S) by ring]
    rw [mul_inv_degree_eq_edgeMult n hn u, Finset.mul_sum]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext v; simp [SimpleGraph.mem_neighborFinset]
    · intro v _; rfl
  simp_rw [hterm]
  -- Swap the order of summation to group by the replaced vertex `v`.
  rw [Finset.sum_comm]
  rw [sum_ellVertex]
  -- Helper sums over `u ∈ A`, `u ∈ B`, `u = tipA`, `u = tipB`:
  set i := cntA S
  set j := cntB S
  set a := hasTipA S
  set b := hasTipB S
  have hsumA_in : (∑ k : Fin n, if EllVertex.inA k ∈ S then (1 : ℝ) else 0) = (i : ℝ) := by
    rw [Finset.sum_boole]; rfl
  have hsumA_out : (∑ k : Fin n, if EllVertex.inA k ∉ S then (1 : ℝ) else 0) = ((n - i : ℕ) : ℝ) := by
    rw [Finset.sum_boole, cntA_notMem]
  have hsumB_in : (∑ k : Fin n, if EllVertex.inB k ∈ S then (1 : ℝ) else 0) = (j : ℝ) := by
    rw [Finset.sum_boole]; rfl
  have hsumB_out : (∑ k : Fin n, if EllVertex.inB k ∉ S then (1 : ℝ) else 0) = ((n - j : ℕ) : ℝ) := by
    rw [Finset.sum_boole, cntB_notMem]
  have htipA_in : (if EllVertex.tipA ∈ S then (1 : ℝ) else 0) = (a : ℝ) := by
    simp [a, hasTipA]
  have htipA_out : (if EllVertex.tipA ∉ S then (1 : ℝ) else 0) = ((1 - a : ℕ) : ℝ) := by
    by_cases h : EllVertex.tipA ∈ S <;> simp [a, hasTipA, h]
  have htipB_in : (if EllVertex.tipB ∈ S then (1 : ℝ) else 0) = (b : ℝ) := by
    simp [b, hasTipB]
  have htipB_out : (if EllVertex.tipB ∉ S then (1 : ℝ) else 0) = ((1 - b : ℕ) : ℝ) := by
    by_cases h : EllVertex.tipB ∈ S <;> simp [b, hasTipB, h]
  -- Evaluate the 4 child groups: `v = inA k`, `v = inB k`, `v = tipA`, `v = tipB`.
  have hchildA :
      (∑ k : Fin n, ∑ u : EllVertex n,
        if (ellGraph n).Adj u (.inA k) then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u (.inA k)) - f S) else 0) =
      r * (((n - i : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a)) *
        (g (i + 1) j a b - g i j a b) +
      (i : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
        (2 * n : ℕ) * ((1 - a : ℕ) : ℝ)) * (g (i - 1) j a b - g i j a b) := by
    have hk : ∀ k : Fin n,
        (∑ u : EllVertex n, if (ellGraph n).Adj u (.inA k) then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u (.inA k)) - f S) else 0) =
        if EllVertex.inA k ∈ S then
          (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
            (2 * n : ℕ) * ((1 - a : ℕ) : ℝ)) * (g (i - 1) j a b - g i j a b)
        else
          r * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a) *
            (g (i + 1) j a b - g i j a b) := by
      intro k
      rw [sum_ellVertex]
      by_cases hmem : EllVertex.inA k ∈ S
      · rw [if_pos hmem]
        -- `inA k ∈ S`: only resident parents `u ∉ S` change `S` (to `S.erase (inA k)`).
        have hdiff : f (S.erase (.inA k)) - f S = g (i - 1) j a b - g i j a b := by
          simp [f, i, j, a, b, cntA_erase_inA S k hmem, cntB_erase_inA, hasTipA_erase_inA, hasTipB_erase_inA]
        have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) (.inA k) then
            vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) (.inA k)) - f S) else 0) =
            ((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) * (g (i - 1) j a b - g i j a b) := by
          rw [← hsumA_out, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inA m ∈ S
          · have : replaceOffspring S (.inA m) (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have hne : m ≠ k := fun heq => hm (heq ▸ hmem)
            have : replaceOffspring S (.inA m) (.inA k) = S.erase (.inA k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hne, hm, vertexFitness, edgeMult, this, hdiff]
        have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) (.inA k) then
            vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) (.inA k)) - f S) else 0) =
            ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * (g (i - 1) j a b - g i j a b) := by
          rw [← hsumB_out, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inB m ∈ S
          · have : replaceOffspring S (.inB m) (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have : replaceOffspring S (.inB m) (.inA k) = S.erase (.inA k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        have h3 : (if (ellGraph n).Adj .tipA (.inA k) then
            vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA (.inA k)) - f S) else 0) =
            (2 * n : ℕ) * ((1 - a : ℕ) : ℝ) * (g (i - 1) j a b - g i j a b) := by
          rw [← htipA_out]
          by_cases hm : EllVertex.tipA ∈ S
          · have : replaceOffspring S .tipA (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have : replaceOffspring S .tipA (.inA k) = S.erase (.inA k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        have h4 : (if (ellGraph n).Adj .tipB (.inA k) then
            vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB (.inA k)) - f S) else 0) = 0 := by
          simp [ellGraph, ellAdj]
        rw [h1, h2, h3, h4]; ring
      · rw [if_neg hmem]
        -- `inA k ∉ S`: only mutant parents `u ∈ S` change `S` (to `insert (inA k) S`).
        have hdiff : f (insert (.inA k) S) - f S = g (i + 1) j a b - g i j a b := by
          simp [f, i, j, a, b, cntA_insert_inA S k hmem, cntB_insert_inA, hasTipA_insert_inA, hasTipB_insert_inA]
        have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) (.inA k) then
            vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) (.inA k)) - f S) else 0) =
            r * ((n + 1 : ℕ) : ℝ) * (i : ℝ) * (g (i + 1) j a b - g i j a b) := by
          rw [← hsumA_in, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inA m ∈ S
          · have hne : m ≠ k := fun heq => hmem (heq ▸ hm)
            have : replaceOffspring S (.inA m) (.inA k) = insert (.inA k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hne, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S (.inA m) (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) (.inA k) then
            vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) (.inA k)) - f S) else 0) =
            r * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (g (i + 1) j a b - g i j a b) := by
          rw [← hsumB_in, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inB m ∈ S
          · have : replaceOffspring S (.inB m) (.inA k) = insert (.inA k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S (.inB m) (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        have h3 : (if (ellGraph n).Adj .tipA (.inA k) then
            vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA (.inA k)) - f S) else 0) =
            r * (2 * n : ℕ) * (a : ℝ) * (g (i + 1) j a b - g i j a b) := by
          rw [← htipA_in]
          by_cases hm : EllVertex.tipA ∈ S
          · have : replaceOffspring S .tipA (.inA k) = insert (.inA k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S .tipA (.inA k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        have h4 : (if (ellGraph n).Adj .tipB (.inA k) then
            vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB (.inA k)) - f S) else 0) = 0 := by
          simp [ellGraph, ellAdj]
        rw [h1, h2, h3, h4]; ring
    simp_rw [hk, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hca : (Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∈ S)).card = i := rfl
    have hcb : (Finset.univ.filter (fun k : Fin n => EllVertex.inA k ∉ S)).card = n - i := cntA_notMem S
    rw [hca, hcb]; ring
  have hchildB :
      (∑ k : Fin n, ∑ u : EllVertex n,
        if (ellGraph n).Adj u (.inB k) then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u (.inB k)) - f S) else 0) =
      r * (((n - j : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * b)) *
        (g i (j + 1) a b - g i j a b) +
      (j : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
        (2 * n : ℕ) * ((1 - b : ℕ) : ℝ)) * (g i (j - 1) a b - g i j a b) := by
    have hk : ∀ k : Fin n,
        (∑ u : EllVertex n, if (ellGraph n).Adj u (.inB k) then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u (.inB k)) - f S) else 0) =
        if EllVertex.inB k ∈ S then
          (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
            (2 * n : ℕ) * ((1 - b : ℕ) : ℝ)) * (g i (j - 1) a b - g i j a b)
        else
          r * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * b) *
            (g i (j + 1) a b - g i j a b) := by
      intro k
      rw [sum_ellVertex]
      by_cases hmem : EllVertex.inB k ∈ S
      · rw [if_pos hmem]
        have hdiff : f (S.erase (.inB k)) - f S = g i (j - 1) a b - g i j a b := by
          simp [f, i, j, a, b, cntA_erase_inB, cntB_erase_inB S k hmem, hasTipA_erase_inB, hasTipB_erase_inB]
        have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) (.inB k) then
            vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) (.inB k)) - f S) else 0) =
            ((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) * (g i (j - 1) a b - g i j a b) := by
          rw [← hsumA_out, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inA m ∈ S
          · have : replaceOffspring S (.inA m) (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have : replaceOffspring S (.inA m) (.inB k) = S.erase (.inB k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) (.inB k) then
            vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) (.inB k)) - f S) else 0) =
            ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * (g i (j - 1) a b - g i j a b) := by
          rw [← hsumB_out, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inB m ∈ S
          · have : replaceOffspring S (.inB m) (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have hne : m ≠ k := fun heq => hm (heq ▸ hmem)
            have : replaceOffspring S (.inB m) (.inB k) = S.erase (.inB k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hne, hm, vertexFitness, edgeMult, this, hdiff]
        have h3 : (if (ellGraph n).Adj .tipA (.inB k) then
            vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA (.inB k)) - f S) else 0) = 0 := by
          simp [ellGraph, ellAdj]
        have h4 : (if (ellGraph n).Adj .tipB (.inB k) then
            vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB (.inB k)) - f S) else 0) =
            (2 * n : ℕ) * ((1 - b : ℕ) : ℝ) * (g i (j - 1) a b - g i j a b) := by
          rw [← htipB_out]
          by_cases hm : EllVertex.tipB ∈ S
          · have : replaceOffspring S .tipB (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
            simp [this, hm]
          · have : replaceOffspring S .tipB (.inB k) = S.erase (.inB k) := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        rw [h1, h2, h3, h4]; ring
      · rw [if_neg hmem]
        have hdiff : f (insert (.inB k) S) - f S = g i (j + 1) a b - g i j a b := by
          simp [f, i, j, a, b, cntA_insert_inB, cntB_insert_inB S k hmem, hasTipA_insert_inB, hasTipB_insert_inB]
        have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) (.inB k) then
            vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) (.inB k)) - f S) else 0) =
            r * ((n + 1 : ℕ) : ℝ) * (i : ℝ) * (g i (j + 1) a b - g i j a b) := by
          rw [← hsumA_in, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inA m ∈ S
          · have : replaceOffspring S (.inA m) (.inB k) = insert (.inB k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S (.inA m) (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) (.inB k) then
            vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) (.inB k)) - f S) else 0) =
            r * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (g i (j + 1) a b - g i j a b) := by
          rw [← hsumB_in, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : EllVertex.inB m ∈ S
          · have hne : m ≠ k := fun heq => hmem (heq ▸ hm)
            have : replaceOffspring S (.inB m) (.inB k) = insert (.inB k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hne, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S (.inB m) (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        have h3 : (if (ellGraph n).Adj .tipA (.inB k) then
            vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA (.inB k)) - f S) else 0) = 0 := by
          simp [ellGraph, ellAdj]
        have h4 : (if (ellGraph n).Adj .tipB (.inB k) then
            vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB (.inB k)) - f S) else 0) =
            r * (2 * n : ℕ) * (b : ℝ) * (g i (j + 1) a b - g i j a b) := by
          rw [← htipB_in]
          by_cases hm : EllVertex.tipB ∈ S
          · have : replaceOffspring S .tipB (.inB k) = insert (.inB k) S := by
              simp [replaceOffspring, hm]
            simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
          · have : replaceOffspring S .tipB (.inB k) = S := by
              simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
            simp [this, hm]
        rw [h1, h2, h3, h4]; ring
    simp_rw [hk, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hca : (Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∈ S)).card = j := rfl
    have hcb : (Finset.univ.filter (fun k : Fin n => EllVertex.inB k ∉ S)).card = n - j := cntB_notMem S
    rw [hca, hcb]; ring
  have hchildTipA :
      (∑ u : EllVertex n,
        if (ellGraph n).Adj u .tipA then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u .tipA) - f S) else 0) =
      r * (((1 - a : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + (2 * n : ℕ) * b)) *
        (g i j (a + 1) b - g i j a b) +
      (a : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - b : ℕ) : ℝ)) *
        (g i j (a - 1) b - g i j a b) := by
    rw [sum_ellVertex]
    by_cases hmem : EllVertex.tipA ∈ S
    · have ha1 : a = 1 := by simp [a, hasTipA, hmem]
      have hdiff : f (S.erase .tipA) - f S = g i j (a - 1) b - g i j a b := by
        obtain ⟨c1, c2, c3, c4⟩ := counts_erase_tipA S hmem
        simp [f, i, j, a, b, c1, c2, c3, c4]
      have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) .tipA then
          vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) .tipA) - f S) else 0) =
          ((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) * (g i j (a - 1) b - g i j a b) := by
        rw [← hsumA_out, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : EllVertex.inA m ∈ S
        · have : replaceOffspring S (.inA m) .tipA = S := by
            simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
          simp [this, hm]
        · have : replaceOffspring S (.inA m) .tipA = S.erase .tipA := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
      have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) .tipA then
          vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) .tipA) - f S) else 0) = 0 := by
        simp [ellGraph, ellAdj]
      have h3 : (if (ellGraph n).Adj .tipA .tipA then
          vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA .tipA) - f S) else 0) = 0 := by
        simp [ellGraph]
      have h4 : (if (ellGraph n).Adj .tipB .tipA then
          vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB .tipA) - f S) else 0) =
          (2 * n : ℕ) * ((1 - b : ℕ) : ℝ) * (g i j (a - 1) b - g i j a b) := by
        rw [← htipB_out]
        by_cases hm : EllVertex.tipB ∈ S
        · have : replaceOffspring S .tipB .tipA = S := by
            simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
          simp [this, hm]
        · have : replaceOffspring S .tipB .tipA = S.erase .tipA := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
      rw [h1, h2, h3, h4, ha1]; norm_num; ring
    · have ha0 : a = 0 := by simp [a, hasTipA, hmem]
      have hdiff : f (insert .tipA S) - f S = g i j (a + 1) b - g i j a b := by
        obtain ⟨c1, c2, c3, c4⟩ := counts_insert_tipA S hmem
        simp [f, i, j, a, b, c1, c2, c3, c4]
      have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) .tipA then
          vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) .tipA) - f S) else 0) =
          r * ((n + 1 : ℕ) : ℝ) * (i : ℝ) * (g i j (a + 1) b - g i j a b) := by
        rw [← hsumA_in, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : EllVertex.inA m ∈ S
        · have : replaceOffspring S (.inA m) .tipA = insert .tipA S := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        · have : replaceOffspring S (.inA m) .tipA = S := by
            simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
          simp [this, hm]
      have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) .tipA then
          vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) .tipA) - f S) else 0) = 0 := by
        simp [ellGraph, ellAdj]
      have h3 : (if (ellGraph n).Adj .tipA .tipA then
          vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA .tipA) - f S) else 0) = 0 := by
        simp [ellGraph]
      have h4 : (if (ellGraph n).Adj .tipB .tipA then
          vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB .tipA) - f S) else 0) =
          r * (2 * n : ℕ) * (b : ℝ) * (g i j (a + 1) b - g i j a b) := by
        rw [← htipB_in]
        by_cases hm : EllVertex.tipB ∈ S
        · have : replaceOffspring S .tipB .tipA = insert .tipA S := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        · have : replaceOffspring S .tipB .tipA = S := by
            simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
          simp [this, hm]
      rw [h1, h2, h3, h4, ha0]; norm_num; ring
  have hchildTipB :
      (∑ u : EllVertex n,
        if (ellGraph n).Adj u .tipB then
          vertexFitness r S u * edgeMult n u * (f (replaceOffspring S u .tipB) - f S) else 0) =
      r * (((1 - b : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a)) *
        (g i j a (b + 1) - g i j a b) +
      (b : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - a : ℕ) : ℝ)) *
        (g i j a (b - 1) - g i j a b) := by
    rw [sum_ellVertex]
    by_cases hmem : EllVertex.tipB ∈ S
    · have hb1 : b = 1 := by simp [b, hasTipB, hmem]
      have hdiff : f (S.erase .tipB) - f S = g i j a (b - 1) - g i j a b := by
        obtain ⟨c1, c2, c3, c4⟩ := counts_erase_tipB S hmem
        simp [f, i, j, a, b, c1, c2, c3, c4]
      have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) .tipB then
          vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) .tipB) - f S) else 0) = 0 := by
        simp [ellGraph, ellAdj]
      have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) .tipB then
          vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) .tipB) - f S) else 0) =
          ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * (g i j a (b - 1) - g i j a b) := by
        rw [← hsumB_out, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : EllVertex.inB m ∈ S
        · have : replaceOffspring S (.inB m) .tipB = S := by
            simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
          simp [this, hm]
        · have : replaceOffspring S (.inB m) .tipB = S.erase .tipB := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
      have h3 : (if (ellGraph n).Adj .tipA .tipB then
          vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA .tipB) - f S) else 0) =
          (2 * n : ℕ) * ((1 - a : ℕ) : ℝ) * (g i j a (b - 1) - g i j a b) := by
        rw [← htipA_out]
        by_cases hm : EllVertex.tipA ∈ S
        · have : replaceOffspring S .tipA .tipB = S := by
            simp [replaceOffspring, hm, Finset.insert_eq_of_mem hmem]
          simp [this, hm]
        · have : replaceOffspring S .tipA .tipB = S.erase .tipB := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
      have h4 : (if (ellGraph n).Adj .tipB .tipB then
          vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB .tipB) - f S) else 0) = 0 := by
        simp [ellGraph]
      rw [h1, h2, h3, h4, hb1]; norm_num; ring
    · have hb0 : b = 0 := by simp [b, hasTipB, hmem]
      have hdiff : f (insert .tipB S) - f S = g i j a (b + 1) - g i j a b := by
        obtain ⟨c1, c2, c3, c4⟩ := counts_insert_tipB S hmem
        simp [f, i, j, a, b, c1, c2, c3, c4]
      have h1 : (∑ m : Fin n, if (ellGraph n).Adj (.inA m) .tipB then
          vertexFitness r S (.inA m) * edgeMult n (.inA m) * (f (replaceOffspring S (.inA m) .tipB) - f S) else 0) = 0 := by
        simp [ellGraph, ellAdj]
      have h2 : (∑ m : Fin n, if (ellGraph n).Adj (.inB m) .tipB then
          vertexFitness r S (.inB m) * edgeMult n (.inB m) * (f (replaceOffspring S (.inB m) .tipB) - f S) else 0) =
          r * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (g i j a (b + 1) - g i j a b) := by
        rw [← hsumB_in, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : EllVertex.inB m ∈ S
        · have : replaceOffspring S (.inB m) .tipB = insert .tipB S := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        · have : replaceOffspring S (.inB m) .tipB = S := by
            simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
          simp [this, hm]
      have h3 : (if (ellGraph n).Adj .tipA .tipB then
          vertexFitness r S .tipA * edgeMult n .tipA * (f (replaceOffspring S .tipA .tipB) - f S) else 0) =
          r * (2 * n : ℕ) * (a : ℝ) * (g i j a (b + 1) - g i j a b) := by
        rw [← htipA_in]
        by_cases hm : EllVertex.tipA ∈ S
        · have : replaceOffspring S .tipA .tipB = insert .tipB S := by simp [replaceOffspring, hm]
          simp [ellGraph, ellAdj, hm, vertexFitness, edgeMult, this, hdiff]
        · have : replaceOffspring S .tipA .tipB = S := by
            simp [replaceOffspring, hm, Finset.erase_eq_of_notMem hmem]
          simp [this, hm]
      have h4 : (if (ellGraph n).Adj .tipB .tipB then
          vertexFitness r S .tipB * edgeMult n .tipB * (f (replaceOffspring S .tipB .tipB) - f S) else 0) = 0 := by
        simp [ellGraph]
      rw [h1, h2, h3, h4, hb0]; norm_num; ring
  rw [hchildA, hchildB, hchildTipA, hchildTipB]
  unfold countDrift
  ring

/-! ### Section 5: Polynomial drift and Submartingale Comparison Principle -/

/-- Pure real-polynomial drift `F(i, j, a, b)` for `H(S) = r^{-|S|} * B(i, j, a, b)`. -/
def polyDrift (n r : ℝ) (B : ℝ → ℝ → ℝ → ℝ → ℝ) (i j a b : ℝ) : ℝ :=
  let gA := (n - i) * ((n + 1) * (i + j) + 2 * n * a)
  let lA := i * ((n + 1) * (2 * n - (i + j)) + 2 * n * (1 - a))
  let gB := (n - j) * ((n + 1) * (i + j) + 2 * n * b)
  let lB := j * ((n + 1) * (2 * n - (i + j)) + 2 * n * (1 - b))
  let ga := (1 - a) * ((n + 1) * i + 2 * n * b)
  let la := a * ((n + 1) * (n - i) + 2 * n * (1 - b))
  let gb := (1 - b) * ((n + 1) * j + 2 * n * a)
  let lb := b * ((n + 1) * (n - j) + 2 * n * (1 - a))
  gA * (B (i + 1) j a b - r * B i j a b) + lA * (r * B (i - 1) j a b - B i j a b) +
  gB * (B i (j + 1) a b - r * B i j a b) + lB * (r * B i (j - 1) a b - B i j a b) +
  ga * (B i j (a + 1) b - r * B i j a b) + la * (r * B i j (a - 1) b - B i j a b) +
  gb * (B i j a (b + 1) - r * B i j a b) + lb * (r * B i j a (b - 1) - B i j a b)

lemma countDrift_eq_polyDrift (n : ℕ) (r : ℝ) (hr : 0 < r)
    (B : ℝ → ℝ → ℝ → ℝ → ℝ) (i j a b : ℕ)
    (hi : i ≤ n) (hj : j ≤ n) (ha : a ≤ 1) (hb : b ≤ 1) :
    countDrift n r (fun i' j' a' b' => r⁻¹ ^ (i' + j' + a' + b') * B i' j' a' b') i j a b =
      r⁻¹ ^ (i + j + a + b) * polyDrift n r B i j a b := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hup : ∀ (k : ℕ) (u v : ℝ),
      r * (r⁻¹ ^ (k + 1) * u - r⁻¹ ^ k * v) = r⁻¹ ^ k * (u - r * v) := by
    intro k u v
    rw [pow_succ]
    field_simp [hr0]
  have hdn : ∀ (c k : ℕ) (u v : ℝ), (c ≠ 0 → 1 ≤ k) →
      (c : ℝ) * (r⁻¹ ^ (k - 1) * u - r⁻¹ ^ k * v) =
        (c : ℝ) * (r⁻¹ ^ k * (r * u - v)) := by
    intro c k u v hck
    by_cases hc : c = 0
    · simp [hc]
    · have hk : 1 ≤ k := hck hc
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hr0]
  have hcast_i : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hi
  have hcast_j : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj
  have hcast_a : ((1 - a : ℕ) : ℝ) = 1 - (a : ℝ) := by
    rw [Nat.cast_sub ha]; norm_num
  have hcast_b : ((1 - b : ℕ) : ℝ) = 1 - (b : ℝ) := by
    rw [Nat.cast_sub hb]; norm_num
  -- Handle `i - 1`, `j - 1`, `a - 1`, `b - 1` when multiplied by `i`, `j`, `a`, `b`:
  have hsub_i : (i : ℝ) * (r * B ((i - 1 : ℕ) : ℝ) j a b - B i j a b) =
      (i : ℝ) * (r * B ((i : ℝ) - 1) j a b - B i j a b) := by
    by_cases h : i = 0
    · simp [h]
    · have h1 : 1 ≤ i := Nat.pos_of_ne_zero h
      rw [Nat.cast_sub h1]; norm_num
  have hsub_j : (j : ℝ) * (r * B i ((j - 1 : ℕ) : ℝ) a b - B i j a b) =
      (j : ℝ) * (r * B i ((j : ℝ) - 1) a b - B i j a b) := by
    by_cases h : j = 0
    · simp [h]
    · have h1 : 1 ≤ j := Nat.pos_of_ne_zero h
      rw [Nat.cast_sub h1]; norm_num
  have hsub_a : (a : ℝ) * (r * B i j ((a - 1 : ℕ) : ℝ) b - B i j a b) =
      (a : ℝ) * (r * B i j ((a : ℝ) - 1) b - B i j a b) := by
    by_cases h : a = 0
    · simp [h]
    · have h1 : 1 ≤ a := Nat.pos_of_ne_zero h
      rw [Nat.cast_sub h1]; norm_num
  have hsub_b : (b : ℝ) * (r * B i j a ((b - 1 : ℕ) : ℝ) - B i j a b) =
      (b : ℝ) * (r * B i j a ((b : ℝ) - 1) - B i j a b) := by
    by_cases h : b = 0
    · simp [h]
    · have h1 : 1 ≤ b := Nat.pos_of_ne_zero h
      rw [Nat.cast_sub h1]; norm_num
  unfold countDrift polyDrift
  dsimp only
  -- Rewrite exponents on up/down steps:
  have e1 : i + 1 + j + a + b = (i + j + a + b) + 1 := by omega
  have e3 : i + (j + 1) + a + b = (i + j + a + b) + 1 := by omega
  have e5 : i + j + (a + 1) + b = (i + j + a + b) + 1 := by omega
  have e7 : i + j + a + (b + 1) = (i + j + a + b) + 1 := by omega
  have e2 : i ≠ 0 → i - 1 + j + a + b = (i + j + a + b) - 1 := by omega
  have e4 : j ≠ 0 → i + (j - 1) + a + b = (i + j + a + b) - 1 := by omega
  have e6 : a ≠ 0 → i + j + (a - 1) + b = (i + j + a + b) - 1 := by omega
  have e8 : b ≠ 0 → i + j + a + (b - 1) = (i + j + a + b) - 1 := by omega
  -- Helper for each of the 4 down terms:
  have t2 : ∀ W : ℝ, (i : ℝ) * W * (r⁻¹ ^ (i - 1 + j + a + b) * B ((i - 1 : ℕ) : ℝ) j a b -
      r⁻¹ ^ (i + j + a + b) * B i j a b) =
      r⁻¹ ^ (i + j + a + b) * ((i : ℝ) * W * (r * B ((i : ℝ) - 1) j a b - B i j a b)) := by
    intro W
    by_cases h0 : i = 0
    · simp [h0]
    · rw [e2 h0]
      have hd := hdn i (i + j + a + b) (B ((i - 1 : ℕ) : ℝ) j a b) (B i j a b) (fun _ => by omega)
      calc (i : ℝ) * W * (r⁻¹ ^ (i + j + a + b - 1) * B ((i - 1 : ℕ) : ℝ) j a b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)
          = W * ((i : ℝ) * (r⁻¹ ^ (i + j + a + b - 1) * B ((i - 1 : ℕ) : ℝ) j a b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)) := by ring
        _ = W * ((i : ℝ) * (r⁻¹ ^ (i + j + a + b) * (r * B ((i - 1 : ℕ) : ℝ) j a b - B i j a b))) := by rw [hd]
        _ = r⁻¹ ^ (i + j + a + b) * (W * ((i : ℝ) * (r * B ((i - 1 : ℕ) : ℝ) j a b - B i j a b))) := by ring
        _ = r⁻¹ ^ (i + j + a + b) * ((i : ℝ) * W * (r * B ((i : ℝ) - 1) j a b - B i j a b)) := by
            rw [hsub_i]; ring
  have t4 : ∀ W : ℝ, (j : ℝ) * W * (r⁻¹ ^ (i + (j - 1) + a + b) * B i ((j - 1 : ℕ) : ℝ) a b -
      r⁻¹ ^ (i + j + a + b) * B i j a b) =
      r⁻¹ ^ (i + j + a + b) * ((j : ℝ) * W * (r * B i ((j : ℝ) - 1) a b - B i j a b)) := by
    intro W
    by_cases h0 : j = 0
    · simp [h0]
    · rw [e4 h0]
      have hd := hdn j (i + j + a + b) (B i ((j - 1 : ℕ) : ℝ) a b) (B i j a b) (fun _ => by omega)
      calc (j : ℝ) * W * (r⁻¹ ^ (i + j + a + b - 1) * B i ((j - 1 : ℕ) : ℝ) a b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)
          = W * ((j : ℝ) * (r⁻¹ ^ (i + j + a + b - 1) * B i ((j - 1 : ℕ) : ℝ) a b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)) := by ring
        _ = W * ((j : ℝ) * (r⁻¹ ^ (i + j + a + b) * (r * B i ((j - 1 : ℕ) : ℝ) a b - B i j a b))) := by rw [hd]
        _ = r⁻¹ ^ (i + j + a + b) * (W * ((j : ℝ) * (r * B i ((j - 1 : ℕ) : ℝ) a b - B i j a b))) := by ring
        _ = r⁻¹ ^ (i + j + a + b) * ((j : ℝ) * W * (r * B i ((j : ℝ) - 1) a b - B i j a b)) := by
            rw [hsub_j]; ring
  have t6 : ∀ W : ℝ, (a : ℝ) * W * (r⁻¹ ^ (i + j + (a - 1) + b) * B i j ((a - 1 : ℕ) : ℝ) b -
      r⁻¹ ^ (i + j + a + b) * B i j a b) =
      r⁻¹ ^ (i + j + a + b) * ((a : ℝ) * W * (r * B i j ((a : ℝ) - 1) b - B i j a b)) := by
    intro W
    by_cases h0 : a = 0
    · simp [h0]
    · rw [e6 h0]
      have hd := hdn a (i + j + a + b) (B i j ((a - 1 : ℕ) : ℝ) b) (B i j a b) (fun _ => by omega)
      calc (a : ℝ) * W * (r⁻¹ ^ (i + j + a + b - 1) * B i j ((a - 1 : ℕ) : ℝ) b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)
          = W * ((a : ℝ) * (r⁻¹ ^ (i + j + a + b - 1) * B i j ((a - 1 : ℕ) : ℝ) b -
              r⁻¹ ^ (i + j + a + b) * B i j a b)) := by ring
        _ = W * ((a : ℝ) * (r⁻¹ ^ (i + j + a + b) * (r * B i j ((a - 1 : ℕ) : ℝ) b - B i j a b))) := by rw [hd]
        _ = r⁻¹ ^ (i + j + a + b) * (W * ((a : ℝ) * (r * B i j ((a - 1 : ℕ) : ℝ) b - B i j a b))) := by ring
        _ = r⁻¹ ^ (i + j + a + b) * ((a : ℝ) * W * (r * B i j ((a : ℝ) - 1) b - B i j a b)) := by
            rw [hsub_a]; ring
  have t8 : ∀ W : ℝ, (b : ℝ) * W * (r⁻¹ ^ (i + j + a + (b - 1)) * B i j a ((b - 1 : ℕ) : ℝ) -
      r⁻¹ ^ (i + j + a + b) * B i j a b) =
      r⁻¹ ^ (i + j + a + b) * ((b : ℝ) * W * (r * B i j a ((b : ℝ) - 1) - B i j a b)) := by
    intro W
    by_cases h0 : b = 0
    · simp [h0]
    · rw [e8 h0]
      have hd := hdn b (i + j + a + b) (B i j a ((b - 1 : ℕ) : ℝ)) (B i j a b) (fun _ => by omega)
      calc (b : ℝ) * W * (r⁻¹ ^ (i + j + a + b - 1) * B i j a ((b - 1 : ℕ) : ℝ) -
              r⁻¹ ^ (i + j + a + b) * B i j a b)
          = W * ((b : ℝ) * (r⁻¹ ^ (i + j + a + b - 1) * B i j a ((b - 1 : ℕ) : ℝ) -
              r⁻¹ ^ (i + j + a + b) * B i j a b)) := by ring
        _ = W * ((b : ℝ) * (r⁻¹ ^ (i + j + a + b) * (r * B i j a ((b - 1 : ℕ) : ℝ) - B i j a b))) := by rw [hd]
        _ = r⁻¹ ^ (i + j + a + b) * (W * ((b : ℝ) * (r * B i j a ((b - 1 : ℕ) : ℝ) - B i j a b))) := by ring
        _ = r⁻¹ ^ (i + j + a + b) * ((b : ℝ) * W * (r * B i j a ((b : ℝ) - 1) - B i j a b)) := by
            rw [hsub_b]; ring
  -- Rewrite all 4 up terms and 4 down terms:
  rw [e1, e3, e5, e7, t2, t4, t6, t8]
  have u1 : ∀ W u v : ℝ, r * W * (r⁻¹ ^ (i + j + a + b + 1) * u - r⁻¹ ^ (i + j + a + b) * v) =
      r⁻¹ ^ (i + j + a + b) * (W * (u - r * v)) := by
    intro W u v
    calc r * W * (r⁻¹ ^ (i + j + a + b + 1) * u - r⁻¹ ^ (i + j + a + b) * v)
        = W * (r * (r⁻¹ ^ (i + j + a + b + 1) * u - r⁻¹ ^ (i + j + a + b) * v)) := by ring
      _ = W * (r⁻¹ ^ (i + j + a + b) * (u - r * v)) := by rw [hup]
      _ = r⁻¹ ^ (i + j + a + b) * (W * (u - r * v)) := by ring
  rw [u1, u1, u1, u1]
  simp only [hcast_i, hcast_j, hcast_a, hcast_b, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Submartingale Comparison Principle: any symmetric barrier `B` with nonnegative polynomial drift
and strict initial excess certifies `Φ_{ℓ_{2n+2}}(r) < Φ_0(r)`. -/
lemma suppression_of_barrier (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r)
    (x : Finset (EllVertex n) → ℝ) (hx : IsFixationProb (ellGraph n) r x)
    (B : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hB0 : 0 < B 0 0 0 0)
    (hBN : B n n 1 1 ≤ B 0 0 0 0)
    (hSymC : B 0 1 0 0 = B 1 0 0 0)
    (hSymT : B 0 0 0 1 = B 0 0 1 0)
    (hInit : ((n : ℝ) + 1) * B 0 0 0 0 < (n : ℝ) * B 1 0 0 0 + B 0 0 1 0)
    (hDrift : ∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      0 ≤ polyDrift n r B i j a b) :
    uniformFixProb x < wellMixedFixProb (2 * n + 2) r := by
  have hn1 : 1 ≤ n := by omega
  have hr0 : 0 < r := by linarith
  set q : ℝ := r⁻¹
  have hq_pos : 0 < q := inv_pos.mpr hr0
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hr
  set N : ℕ := 2 * n + 2
  have hqN_lt1 : q ^ N < 1 := pow_lt_one₀ (le_of_lt hq_pos) hq_lt1 (by omega)
  have h1mqN_pos : 0 < 1 - q ^ N := by linarith
  -- Step 1: `0 ≤ x S` for all `S` by the Discrete Maximum Principle.
  have hx_nonneg : ∀ S, 0 ≤ x S :=
    superharmonic_nonneg n hn1 r hr0 x (by rw [hx.1]) (by rw [hx.2.1]; norm_num)
      (fun S _ _ => le_of_eq (hx.2.2 S))
  -- Step 2: `H(S) = q^|S| B(cntA S, cntB S, hasTipA S, hasTipB S)` is subharmonic.
  let H : Finset (EllVertex n) → ℝ :=
    fun S => q ^ S.card * B (cntA S) (cntB S) (hasTipA S) (hasTipB S)
  have hH_sub : ∀ S : Finset (EllVertex n), H S ≤ moranStep (ellGraph n) r H S := by
    intro S
    suffices h : 0 ≤ moranStep (ellGraph n) r H S - H S by linarith
    rw [moranStep_sub_self n hn1 r hr0 H S]
    apply mul_nonneg (le_of_lt (inv_pos.mpr (totalFitness_pos n r hr0 S)))
    have hfac : 0 < (2 * n * (n + 1) : ℝ) := by positivity
    have hEq : H = fun T => q ^ (cntA T + cntB T + hasTipA T + hasTipB T) *
        B (cntA T) (cntB T) (hasTipA T) (hasTipB T) := by
      funext T; simp [H, card_eq_sum_counts]
    have hmul : 0 ≤ (2 * n * (n + 1) : ℝ) * rawDrift n r H S := by
      rw [hEq, rawDrift_eq_countDrift n hn1 r (fun i j a b => q ^ (i + j + a + b) * B i j a b) S]
      rw [countDrift_eq_polyDrift n r hr0 B (cntA S) (cntB S) (hasTipA S) (hasTipB S)
        (cntA_le S) (cntB_le S) (hasTipA_le S) (hasTipB_le S)]
      exact mul_nonneg (pow_nonneg (le_of_lt hq_pos) _)
        (hDrift _ _ _ _ (cntA_le S) (cntB_le S) (hasTipA_le S) (hasTipB_le S))
    nlinarith
  -- Step 3: `g S = B_0 * (1 - x S) + q^N * B_N * x S - H S` is superharmonic with `g ∅ = g univ = 0`.
  let g : Finset (EllVertex n) → ℝ :=
    fun S => B 0 0 0 0 * (1 - x S) + q ^ N * B n n 1 1 * x S - H S
  have hg_nonneg : ∀ S, 0 ≤ g S := by
    apply superharmonic_nonneg n hn1 r hr0 g
    · simp only [g, H, hx.1, Finset.card_empty, pow_zero, one_mul]
      obtain ⟨c1, c2, c3, c4⟩ := counts_empty n
      simp [c1, c2, c3, c4]
    · simp only [g, H, hx.2.1, Finset.card_univ, card_ellVertex]
      obtain ⟨c1, c2, c3, c4⟩ := counts_univ n
      simp [N, c1, c2, c3, c4]
    · intro S _ _
      have hdecomp : g = fun T =>
          (B 0 0 0 0 + (q ^ N * B n n 1 1 - B 0 0 0 0) * x T) - H T := by
        funext T; simp only [g]; ring
      rw [hdecomp, moranStep_sub, moranStep_add, moranStep_const n hn1 r hr0, moranStep_smul, hx.2.2 S]
      have := hH_sub S
      linarith
  -- Step 4: Since `B_N ≤ B_0` and `0 ≤ x S`, `H S ≤ B_0 * (1 - (1 - q^N) * x S)`.
  have hH_le : ∀ S, H S ≤ B 0 0 0 0 * (1 - (1 - q ^ N) * x S) := by
    intro S
    have h1 := hg_nonneg S
    have h2 : q ^ N * B n n 1 1 * x S ≤ q ^ N * B 0 0 0 0 * x S := by
      have hqx : 0 ≤ q ^ N * x S := mul_nonneg (pow_nonneg (le_of_lt hq_pos) _) (hx_nonneg S)
      nlinarith
    simp only [g] at h1
    linarith
  -- Step 5: Average over all `N = 2n + 2` singletons `{v}`.
  have hsum_le : (∑ v : EllVertex n, H {v}) ≤
      ∑ v : EllVertex n, B 0 0 0 0 * (1 - (1 - q ^ N) * x {v}) :=
    Finset.sum_le_sum (fun v _ => hH_le {v})
  have hLHS : (∑ v : EllVertex n, H {v}) =
      2 * q * ((n : ℝ) * B 1 0 0 0 + B 0 0 1 0) := by
    rw [sum_ellVertex]
    have hA : (∑ i : Fin n, H {.inA i}) = (n : ℝ) * (q * B 1 0 0 0) := by
      have : ∀ i : Fin n, H {.inA i} = q * B 1 0 0 0 := by
        intro i
        obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_inA n i
        simp [H, c1, c2, c3, c4]
      simp [this]
    have hB : (∑ j : Fin n, H {.inB j}) = (n : ℝ) * (q * B 1 0 0 0) := by
      have : ∀ j : Fin n, H {.inB j} = q * B 1 0 0 0 := by
        intro j
        obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_inB n j
        simp [H, c1, c2, c3, c4, hSymC]
      simp [this]
    have htA : H {.tipA} = q * B 0 0 1 0 := by
      obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_tipA n
      simp [H, c1, c2, c3, c4]
    have htB : H {.tipB} = q * B 0 0 1 0 := by
      obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_tipB n
      simp [H, c1, c2, c3, c4, hSymT]
    rw [hA, hB, htA, htB]; ring
  have hRHS : (∑ v : EllVertex n, B 0 0 0 0 * (1 - (1 - q ^ N) * x {v})) =
      (N : ℝ) * B 0 0 0 0 * (1 - (1 - q ^ N) * uniformFixProb x) := by
    unfold uniformFixProb
    rw [card_ellVertex]
    have hN0 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_ellVertex, nsmul_eq_mul, N]
    field_simp [hN0]
  rw [hLHS, hRHS] at hsum_le
  have hN_cast : (N : ℝ) = 2 * ((n : ℝ) + 1) := by
    simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hN_cast] at hsum_le
  have hstrict : 2 * q * (((n : ℝ) + 1) * B 0 0 0 0) < 2 * q * ((n : ℝ) * B 1 0 0 0 + B 0 0 1 0) :=
    mul_lt_mul_of_pos_left hInit (by positivity)
  have hcomb : 2 * ((n : ℝ) + 1) * B 0 0 0 0 * q <
      2 * ((n : ℝ) + 1) * B 0 0 0 0 * (1 - (1 - q ^ N) * uniformFixProb x) := by
    linarith
  have hpos_pref : 0 < 2 * ((n : ℝ) + 1) * B 0 0 0 0 := by positivity
  have hcancel : q < 1 - (1 - q ^ N) * uniformFixProb x :=
    lt_of_mul_lt_mul_left hcomb (le_of_lt hpos_pref)
  unfold wellMixedFixProb
  rw [lt_div_iff₀ h1mqN_pos]
  linarith

/-! ### Section 6: Verified univariate and bivariate integer polynomial reflection -/

abbrev UPoly := List ℤ
abbrev BPoly := List UPoly

def evalU : UPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => (c : ℝ) + y * evalU cs y

def uAdd : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Int.add a b :: uAdd as bs

def uNeg : UPoly → UPoly
  | [] => []
  | a :: as => Int.neg a :: uNeg as

def uSub : UPoly → UPoly → UPoly
  | [], q => uNeg q
  | p, [] => p
  | a :: as, b :: bs => Int.sub a b :: uSub as bs

def uScaleAux (c : ℤ) : UPoly → UPoly
  | [] => []
  | a :: as => Int.mul c a :: uScaleAux c as

def uScale (c : ℤ) (p : UPoly) : UPoly :=
  match c with
  | .ofNat 0 => []
  | .ofNat 1 => p
  | _ => uScaleAux c p

def uMul : UPoly → UPoly → UPoly
  | [], _ => []
  | c :: cs, q => uAdd (uScale c q) (0 :: uMul cs q)

def uMulR (p : UPoly) : UPoly := uAdd p (0 :: p)

def uTrim : UPoly → UPoly
  | [] => []
  | c :: cs =>
    match uTrim cs with
    | [] => match c with | .ofNat 0 => [] | _ => [c]
    | rest => c :: rest

def uAllNonneg : UPoly → Bool
  | [] => true
  | .ofNat _ :: cs => uAllNonneg cs
  | .negSucc _ :: _ => false

def uHasPos : UPoly → Bool
  | [] => false
  | .ofNat (.succ _) :: _ => true
  | _ :: cs => uHasPos cs

def uIsZero : UPoly → Bool
  | [] => true
  | .ofNat 0 :: cs => uIsZero cs
  | _ :: _ => false

lemma evalU_uAdd (p q : UPoly) (y : ℝ) : evalU (uAdd p q) y = evalU p y + evalU q y := by
  induction p generalizing q with
  | nil => cases q <;> simp [uAdd, evalU]
  | cons a as ih =>
    cases q with
    | nil => simp [uAdd, evalU]
    | cons b bs =>
      simp only [uAdd, evalU, ih bs]
      have : ((Int.add a b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := Int.cast_add a b
      rw [this]; ring

lemma evalU_uNeg (p : UPoly) (y : ℝ) : evalU (uNeg p) y = -evalU p y := by
  induction p with
  | nil => simp [uNeg, evalU]
  | cons a as ih =>
    simp only [uNeg, evalU, ih]
    have : ((Int.neg a : ℤ) : ℝ) = -(a : ℝ) := Int.cast_neg a
    rw [this]; ring

lemma evalU_uSub (p q : UPoly) (y : ℝ) : evalU (uSub p q) y = evalU p y - evalU q y := by
  induction p generalizing q with
  | nil => simp [uSub, evalU, evalU_uNeg]
  | cons a as ih =>
    cases q with
    | nil => simp [uSub, evalU]
    | cons b bs =>
      simp only [uSub, evalU, ih bs]
      have : ((Int.sub a b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := Int.cast_sub a b
      rw [this]; ring

lemma evalU_uScaleAux (c : ℤ) (p : UPoly) (y : ℝ) :
    evalU (uScaleAux c p) y = (c : ℝ) * evalU p y := by
  induction p with
  | nil => simp [uScaleAux, evalU]
  | cons a as ih =>
    simp only [uScaleAux, evalU, ih]
    have : ((Int.mul c a : ℤ) : ℝ) = (c : ℝ) * (a : ℝ) := Int.cast_mul c a
    rw [this]; ring

lemma evalU_uScale (c : ℤ) (p : UPoly) (y : ℝ) :
    evalU (uScale c p) y = (c : ℝ) * evalU p y := by
  unfold uScale
  split
  · simp [evalU]
  · simp
  · exact evalU_uScaleAux c p y

lemma evalU_uMul (p q : UPoly) (y : ℝ) : evalU (uMul p q) y = evalU p y * evalU q y := by
  induction p with
  | nil => simp [uMul, evalU]
  | cons c cs ih =>
    simp only [uMul, evalU_uAdd, evalU_uScale, evalU, ih, Int.cast_zero, zero_add]
    ring

lemma evalU_uMulR (p : UPoly) (y : ℝ) : evalU (uMulR p) y = (1 + y) * evalU p y := by
  simp only [uMulR, evalU_uAdd, evalU, Int.cast_zero, zero_add]
  ring

lemma evalU_uTrim (p : UPoly) (y : ℝ) : evalU (uTrim p) y = evalU p y := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [uTrim]
    cases h : uTrim cs with
    | nil =>
      rw [h] at ih
      simp only [evalU] at ih
      cases c with
      | ofNat n =>
        cases n with
        | zero => change evalU [] y = _; simp [evalU, ← ih]
        | succ m => change evalU [Int.ofNat (m + 1)] y = _; simp [evalU, ← ih]
      | negSucc m => change evalU [Int.negSucc m] y = _; simp [evalU, ← ih]
    | cons r rs =>
      rw [h] at ih
      simp only [evalU]
      rw [← evalU, ih]

lemma evalU_nonneg_of_uAllNonneg (p : UPoly) (hp : uAllNonneg p = true) (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ evalU p y := by
  induction p with
  | nil => simp [evalU]
  | cons c cs ih =>
    cases c with
    | ofNat n =>
      simp only [uAllNonneg] at hp
      simp only [evalU]
      have h1 : (0 : ℝ) ≤ ((Int.ofNat n : ℤ) : ℝ) := by
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_nonneg n
      have h2 : 0 ≤ evalU cs y := ih hp
      nlinarith
    | negSucc n =>
      simp [uAllNonneg] at hp

lemma evalU_pos_of_uAllNonneg_uHasPos (p : UPoly) (hn : uAllNonneg p = true)
    (hp : uHasPos p = true) (y : ℝ) (hy : 0 < y) : 0 < evalU p y := by
  induction p with
  | nil => simp [uHasPos] at hp
  | cons c cs ih =>
    cases c with
    | ofNat n =>
      simp only [uAllNonneg] at hn
      cases n with
      | zero =>
        simp only [uHasPos] at hp
        simp only [evalU, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_add]
        exact mul_pos hy (ih hn hp)
      | succ m =>
        simp only [evalU]
        have h1 : (0 : ℝ) < ((Int.ofNat (m + 1) : ℤ) : ℝ) := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_pos.mpr (Nat.succ_pos m)
        have h2 : 0 ≤ evalU cs y := evalU_nonneg_of_uAllNonneg cs hn y (le_of_lt hy)
        nlinarith
    | negSucc n =>
      simp [uAllNonneg] at hn

lemma evalU_eq_zero_of_uIsZero (p : UPoly) (hp : uIsZero p = true) (y : ℝ) : evalU p y = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [uIsZero] at hp
        simp [evalU, ih hp]
      | succ m =>
        change false = true at hp
        cases hp
    | negSucc m =>
      change false = true at hp
      cases hp

def evalB : BPoly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, x, y => evalU r y + x * evalB rs x y

def bAdd : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => uAdd a b :: bAdd as bs

def bNeg : BPoly → BPoly
  | [] => []
  | a :: as => uNeg a :: bNeg as

def bSub : BPoly → BPoly → BPoly
  | [], q => bNeg q
  | p, [] => p
  | a :: as, b :: bs => uSub a b :: bSub as bs

def bScaleAux (c : ℤ) : BPoly → BPoly
  | [] => []
  | a :: as => uScaleAux c a :: bScaleAux c as

def bScale (c : ℤ) (p : BPoly) : BPoly :=
  match c with
  | .ofNat 0 => []
  | .ofNat 1 => p
  | _ => bScaleAux c p

def bMulY1 : BPoly → BPoly
  | [] => []
  | r :: rs => (match r with | [] => [] | _ => 0 :: r) :: bMulY1 rs

def bMulX : UPoly → BPoly → BPoly
  | [], _ => []
  | c :: cs, p => bAdd (bScale c p) ([] :: bMulX cs p)

def bAllNonneg : BPoly → Bool
  | [] => true
  | r :: rs => match uAllNonneg r with | true => bAllNonneg rs | false => false

def bStrictAtX0 : BPoly → Bool
  | [] => false
  | r0 :: rs =>
    match uAllNonneg r0 with
    | true => match uHasPos r0 with | true => bAllNonneg rs | false => false
    | false => false

def bIsZero : BPoly → Bool
  | [] => true
  | r :: rs => match uIsZero r with | true => bIsZero rs | false => false

lemma evalB_bAdd (p q : BPoly) (x y : ℝ) : evalB (bAdd p q) x y = evalB p x y + evalB q x y := by
  induction p generalizing q with
  | nil => cases q <;> simp [bAdd, evalB]
  | cons a as ih =>
    cases q with
    | nil => simp [bAdd, evalB]
    | cons b bs =>
      simp only [bAdd, evalB, evalU_uAdd, ih bs]
      ring

lemma evalB_bNeg (p : BPoly) (x y : ℝ) : evalB (bNeg p) x y = -evalB p x y := by
  induction p with
  | nil => simp [bNeg, evalB]
  | cons a as ih =>
    simp only [bNeg, evalB, evalU_uNeg, ih]
    ring

lemma evalB_bSub (p q : BPoly) (x y : ℝ) : evalB (bSub p q) x y = evalB p x y - evalB q x y := by
  induction p generalizing q with
  | nil => simp [bSub, evalB, evalB_bNeg]
  | cons a as ih =>
    cases q with
    | nil => simp [bSub, evalB]
    | cons b bs =>
      simp only [bSub, evalB, evalU_uSub, ih bs]
      ring

lemma evalB_bScaleAux (c : ℤ) (p : BPoly) (x y : ℝ) :
    evalB (bScaleAux c p) x y = (c : ℝ) * evalB p x y := by
  induction p with
  | nil => simp [bScaleAux, evalB]
  | cons a as ih =>
    simp only [bScaleAux, evalB, evalU_uScaleAux, ih]
    ring

lemma evalB_bScale (c : ℤ) (p : BPoly) (x y : ℝ) :
    evalB (bScale c p) x y = (c : ℝ) * evalB p x y := by
  unfold bScale
  split
  · simp [evalB]
  · simp
  · exact evalB_bScaleAux c p x y

lemma evalB_bMulY1 (p : BPoly) (x y : ℝ) : evalB (bMulY1 p) x y = y * evalB p x y := by
  induction p with
  | nil => simp [bMulY1, evalB]
  | cons r rs ih =>
    cases r with
    | nil => simp [bMulY1, evalB, evalU, ih]; ring
    | cons a as =>
      simp only [bMulY1, evalB, evalU, ih, Int.cast_zero, zero_add]
      ring

lemma evalB_bMulX (u : UPoly) (p : BPoly) (x y : ℝ) :
    evalB (bMulX u p) x y = evalU u x * evalB p x y := by
  induction u with
  | nil => simp [bMulX, evalU, evalB]
  | cons c cs ih =>
    simp only [bMulX, evalB_bAdd, evalB_bScale, evalB, evalU, ih, zero_add]
    ring

lemma evalB_nonneg_of_bAllNonneg (p : BPoly) (hp : bAllNonneg p = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evalB p x y := by
  induction p with
  | nil => simp [evalB]
  | cons r rs ih =>
    simp only [bAllNonneg] at hp
    cases h : uAllNonneg r
    · rw [h] at hp; cases hp
    · rw [h] at hp
      simp only [evalB]
      have h1 := evalU_nonneg_of_uAllNonneg r h y hy
      have h2 := ih hp
      nlinarith

lemma evalB_pos_of_bStrictAtX0 (p : BPoly) (hp : bStrictAtX0 p = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : 0 < evalB p x y := by
  cases p with
  | nil => simp [bStrictAtX0] at hp
  | cons r0 rs =>
    simp only [bStrictAtX0] at hp
    cases h1 : uAllNonneg r0
    · rw [h1] at hp; cases hp
    · rw [h1] at hp
      cases h2 : uHasPos r0
      · rw [h2] at hp; cases hp
      · rw [h2] at hp
        simp only [evalB]
        have hr0 := evalU_pos_of_uAllNonneg_uHasPos r0 h1 h2 y hy
        have hrs := evalB_nonneg_of_bAllNonneg rs hp x y hx (le_of_lt hy)
        nlinarith

lemma evalB_eq_zero_of_bIsZero (p : BPoly) (hp : bIsZero p = true) (x y : ℝ) :
    evalB p x y = 0 := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [bIsZero] at hp
    cases h : uIsZero r
    · rw [h] at hp; cases hp
    · rw [h] at hp
      simp [evalB, evalU_eq_zero_of_uIsZero r h y, ih hp]

/-! ### Section 7: Exact rational-function suppression verifier for fixed `n` (`n = 2, 3`) -/

def checkStateN (n : ℕ) (getP : ℕ → ℕ → ℕ → ℕ → UPoly) (i j a b : ℕ) : Bool :=
  let ps := getP i j a b
  let gA := (n - i) * ((n + 1) * i + (n + 1) * j + 2 * n * a)
  let lA := i * ((n + 1) * (n - i) + (n + 1) * (n - j) + 2 * n * (1 - a))
  let gB := (n - j) * ((n + 1) * i + (n + 1) * j + 2 * n * b)
  let lB := j * ((n + 1) * (n - i) + (n + 1) * (n - j) + 2 * n * (1 - b))
  let ga := (1 - a) * ((n + 1) * i + 2 * n * b)
  let la := a * ((n + 1) * (n - i) + 2 * n * (1 - b))
  let gb := (1 - b) * ((n + 1) * j + 2 * n * a)
  let lb := b * ((n + 1) * (n - j) + 2 * n * (1 - a))
  let t1 := match gA with | 0 => [] | _ => uScale (Int.ofNat gA) (uMulR (uSub (getP (i + 1) j a b) ps))
  let t2 := match lA with | 0 => [] | _ => uScale (Int.ofNat lA) (uSub (getP (i - 1) j a b) ps)
  let t3 := match gB with | 0 => [] | _ => uScale (Int.ofNat gB) (uMulR (uSub (getP i (j + 1) a b) ps))
  let t4 := match lB with | 0 => [] | _ => uScale (Int.ofNat lB) (uSub (getP i (j - 1) a b) ps)
  let t5 := match ga with | 0 => [] | _ => uScale (Int.ofNat ga) (uMulR (uSub (getP i j (a + 1) b) ps))
  let t6 := match la with | 0 => [] | _ => uScale (Int.ofNat la) (uSub (getP i j (a - 1) b) ps)
  let t7 := match gb with | 0 => [] | _ => uScale (Int.ofNat gb) (uMulR (uSub (getP i j a (b + 1)) ps))
  let t8 := match lb with | 0 => [] | _ => uScale (Int.ofNat lb) (uSub (getP i j a (b - 1)) ps)
  uIsZero (uAdd (uAdd (uAdd t1 t2) (uAdd t3 t4)) (uAdd (uAdd t5 t6) (uAdd t7 t8)))

lemma evalU_match_scale (k : ℕ) (p : UPoly) (y : ℝ) :
    evalU (match k with | 0 => [] | _ => uScale (Int.ofNat k) p) y = (k : ℝ) * evalU p y := by
  cases k with
  | zero => simp [evalU]
  | succ m =>
    change evalU (uScale (Int.ofNat (m + 1)) p) y = _
    rw [evalU_uScale]
    simp

lemma countDrift_eq_zero_of_checkStateN (n : ℕ) (r : ℝ) (Q : UPoly)
    (getP : ℕ → ℕ → ℕ → ℕ → UPoly) (i j a b : ℕ)
    (hchk : checkStateN n getP i j a b = true) :
    countDrift n r (fun i' j' a' b' => evalU (getP i' j' a' b') (r - 1) / evalU Q (r - 1)) i j a b = 0 := by
  have hev := evalU_eq_zero_of_uIsZero _ hchk (r - 1)
  simp only [evalU_uAdd, evalU_match_scale, evalU_uMulR, evalU_uSub] at hev
  have hr : 1 + (r - 1) = r := by ring
  rw [hr] at hev
  unfold countDrift
  dsimp only
  have hdiv : ∀ (w u v : ℝ), w * (u / evalU Q (r - 1) - v / evalU Q (r - 1)) =
      (w * (u - v)) / evalU Q (r - 1) := by
    intro w u v; ring
  have hdiv_r : ∀ (w u v : ℝ), r * w * (u / evalU Q (r - 1) - v / evalU Q (r - 1)) =
      (w * (r * (u - v))) / evalU Q (r - 1) := by
    intro w u v; ring
  rw [hdiv_r, hdiv, hdiv_r, hdiv, hdiv_r, hdiv, hdiv_r, hdiv]
  have hsum :
      (∀ x1 x2 x3 x4 x5 x6 x7 x8 q : ℝ,
        x1 / q + x2 / q + x3 / q + x4 / q + x5 / q + x6 / q + x7 / q + x8 / q =
        (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) / q) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 q; ring
  rw [hsum]
  have hnum :
      ((n - i : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a) *
        (r * (evalU (getP (i + 1) j a b) (r - 1) - evalU (getP i j a b) (r - 1))) +
      (i : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
        (2 * n : ℕ) * ((1 - a : ℕ) : ℝ)) *
        (evalU (getP (i - 1) j a b) (r - 1) - evalU (getP i j a b) (r - 1)) +
      ((n - j : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + ((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * b) *
        (r * (evalU (getP i (j + 1) a b) (r - 1) - evalU (getP i j a b) (r - 1))) +
      (j : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) +
        (2 * n : ℕ) * ((1 - b : ℕ) : ℝ)) *
        (evalU (getP i (j - 1) a b) (r - 1) - evalU (getP i j a b) (r - 1)) +
      ((1 - a : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * i + (2 * n : ℕ) * b) *
        (r * (evalU (getP i j (a + 1) b) (r - 1) - evalU (getP i j a b) (r - 1))) +
      (a : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - b : ℕ) : ℝ)) *
        (evalU (getP i j (a - 1) b) (r - 1) - evalU (getP i j a b) (r - 1)) +
      ((1 - b : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * j + (2 * n : ℕ) * a) *
        (r * (evalU (getP i j a (b + 1)) (r - 1) - evalU (getP i j a b) (r - 1))) +
      (b : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) + (2 * n : ℕ) * ((1 - a : ℕ) : ℝ)) *
        (evalU (getP i j a (b - 1)) (r - 1) - evalU (getP i j a b) (r - 1)) = 0 := by
    push_cast at hev ⊢
    linarith
  rw [hnum, zero_div]

lemma suppressor_of_exact_solution (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r)
    (Q num0 den0 : UPoly) (getP : ℕ → ℕ → ℕ → ℕ → UPoly)
    (hP0 : getP 0 0 0 0 = [])
    (hPN : getP n n 1 1 = Q)
    (hSymC : getP 0 1 0 0 = getP 1 0 0 0)
    (hSymT : getP 0 0 0 1 = getP 0 0 1 0)
    (hQnn : uAllNonneg Q = true) (hQpos : uHasPos Q = true)
    (hNum0 : evalU num0 (r - 1) = r ^ (2 * n + 1))
    (hDen0 : (r - 1) * evalU den0 (r - 1) = r ^ (2 * n + 2) - 1)
    (hStates : ∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬(i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬(i = n ∧ j = n ∧ a = 1 ∧ b = 1) →
      checkStateN n getP i j a b = true)
    (hGapNn : uAllNonneg (uSub (uMul num0 (uScale (Int.ofNat (n + 1)) Q))
      (uMul (uAdd (uScale (Int.ofNat n) (getP 1 0 0 0)) (getP 0 0 1 0)) den0)) = true)
    (hGapPos : uHasPos (uSub (uMul num0 (uScale (Int.ofNat (n + 1)) Q))
      (uMul (uAdd (uScale (Int.ofNat n) (getP 1 0 0 0)) (getP 0 0 1 0)) den0)) = true)
    (x : Finset (EllVertex n) → ℝ) (hx : IsFixationProb (ellGraph n) r x) :
    uniformFixProb x < wellMixedFixProb (2 * n + 2) r := by
  have hn1 : 1 ≤ n := by omega
  have hr0 : 0 < r := by linarith
  have hy_pos : 0 < r - 1 := by linarith
  have hQ_pos : 0 < evalU Q (r - 1) := evalU_pos_of_uAllNonneg_uHasPos Q hQnn hQpos (r - 1) hy_pos
  have hQ_ne : evalU Q (r - 1) ≠ 0 := ne_of_gt hQ_pos
  let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a b => evalU (getP i j a b) (r - 1) / evalU Q (r - 1)
  let xhat : Finset (EllVertex n) → ℝ := fun S => g (cntA S) (cntB S) (hasTipA S) (hasTipB S)
  have hxhat : IsFixationProb (ellGraph n) r xhat := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨c1, c2, c3, c4⟩ := counts_empty n
      simp [xhat, g, c1, c2, c3, c4, hP0, evalU]
    · obtain ⟨c1, c2, c3, c4⟩ := counts_univ n
      simp [xhat, g, c1, c2, c3, c4, hPN, div_self hQ_ne]
    · intro S
      by_cases h0 : S = ∅
      · rw [h0, moranStep_empty n hn1 r hr0]
      · by_cases h1 : S = Finset.univ
        · rw [h1, moranStep_univ n hn1 r hr0]
        · have hnot0 : ¬(cntA S = 0 ∧ cntB S = 0 ∧ hasTipA S = 0 ∧ hasTipB S = 0) := by
            intro hc
            have hcard : S.card = 0 := by rw [card_eq_sum_counts]; omega
            exact h0 (Finset.card_eq_zero.mp hcard)
          have hnot1 : ¬(cntA S = n ∧ cntB S = n ∧ hasTipA S = 1 ∧ hasTipB S = 1) := by
            intro hc
            have hcard : S.card = Fintype.card (EllVertex n) := by
              rw [card_eq_sum_counts, card_ellVertex]; omega
            exact h1 (Finset.eq_univ_of_card S hcard)
          have hchk := hStates (cntA S) (cntB S) (hasTipA S) (hasTipB S)
            (cntA_le S) (cntB_le S) (hasTipA_le S) (hasTipB_le S) hnot0 hnot1
          have hcd := countDrift_eq_zero_of_checkStateN n r Q getP
            (cntA S) (cntB S) (hasTipA S) (hasTipB S) hchk
          have hraw : (2 * n * (n + 1) : ℝ) * rawDrift n r xhat S = 0 := by
            rw [rawDrift_eq_countDrift n hn1 r g S]; exact hcd
          have hfac : (2 * n * (n + 1) : ℝ) ≠ 0 := by positivity
          have hraw0 : rawDrift n r xhat S = 0 := (mul_eq_zero.mp hraw).resolve_left hfac
          have hsub := moranStep_sub_self n hn1 r hr0 xhat S
          rw [hraw0, mul_zero] at hsub
          linarith
  have hxeq : x = xhat := isFixationProb_unique n hn1 r hr0 x xhat hx hxhat
  rw [hxeq]
  -- Evaluate `uniformFixProb xhat`:
  have hphi : uniformFixProb xhat =
      ((n : ℝ) * evalU (getP 1 0 0 0) (r - 1) + evalU (getP 0 0 1 0) (r - 1)) /
      (((n : ℝ) + 1) * evalU Q (r - 1)) := by
    unfold uniformFixProb
    rw [card_ellVertex, sum_ellVertex]
    have hA : (∑ i : Fin n, xhat {.inA i}) = (n : ℝ) * g 1 0 0 0 := by
      have : ∀ i : Fin n, xhat {.inA i} = g 1 0 0 0 := by
        intro i; obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_inA n i
        simp [xhat, c1, c2, c3, c4]
      simp [this]
    have hB : (∑ j : Fin n, xhat {.inB j}) = (n : ℝ) * g 1 0 0 0 := by
      have : ∀ j : Fin n, xhat {.inB j} = g 1 0 0 0 := by
        intro j; obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_inB n j
        simp [xhat, g, c1, c2, c3, c4, hSymC]
      simp [this]
    have htA : xhat {.tipA} = g 0 0 1 0 := by
      obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_tipA n
      simp [xhat, c1, c2, c3, c4]
    have htB : xhat {.tipB} = g 0 0 1 0 := by
      obtain ⟨c1, c2, c3, c4⟩ := counts_singleton_tipB n
      simp [xhat, g, c1, c2, c3, c4, hSymT]
    rw [hA, hB, htA, htB]
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [g, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hQ_ne, hn1_ne]
    ring
  -- Evaluate `wellMixedFixProb (2 * n + 2) r`:
  have hden0_pos : 0 < evalU den0 (r - 1) := by
    have hrN : 1 < r ^ (2 * n + 2) := one_lt_pow₀ hr (by omega)
    nlinarith
  have hphi0 : wellMixedFixProb (2 * n + 2) r = evalU num0 (r - 1) / evalU den0 (r - 1) := by
    unfold wellMixedFixProb
    have hrN0 : r ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hr0)
    have h1m : 1 - r⁻¹ ^ (2 * n + 2) = (r ^ (2 * n + 2) - 1) / r ^ (2 * n + 2) := by
      rw [inv_pow]; field_simp [hrN0]
    have h1mr : 1 - r⁻¹ = (r - 1) / r := by field_simp [ne_of_gt hr0]
    have hpow : r ^ (2 * n + 2) = r * r ^ (2 * n + 1) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ']
    rw [h1m, h1mr]
    have hrN_sub : r ^ (2 * n + 2) - 1 ≠ 0 := by
      have : 1 < r ^ (2 * n + 2) := one_lt_pow₀ hr (by omega); linarith
    have hden0_ne : evalU den0 (r - 1) ≠ 0 := ne_of_gt hden0_pos
    have hnum_eq : evalU num0 (r - 1) * (r - 1) = r ^ (2 * n + 1) * (r - 1) := by rw [hNum0]
    field_simp [ne_of_gt hr0, hrN0, hrN_sub, hden0_ne]
    rw [← hDen0, hpow, hNum0]
    ring
  rw [hphi, hphi0]
  have hgap := evalU_pos_of_uAllNonneg_uHasPos _ hGapNn hGapPos (r - 1) hy_pos
  simp only [evalU_uSub, evalU_uMul, evalU_uScale, evalU_uAdd,
    Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hgap
  push_cast at hgap
  rw [div_lt_div_iff₀ (by positivity) hden0_pos]
  linarith

/-! ### Section 8: Univariate and bivariate degree-4 hypergeometric positivity -/

/-- `f : ℝ → ℝ` is a polynomial of degree at most `d`. -/
def IsDegLe (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : Fin (d + 1) → ℝ, ∀ t : ℝ, f t = ∑ k : Fin (d + 1), c k * t ^ (k : ℕ)

lemma isDegLe_const (d : ℕ) (a : ℝ) : IsDegLe d (fun _ => a) := by
  refine ⟨fun k => if (k : ℕ) = 0 then a else 0, fun t => ?_⟩
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma isDegLe_id (d : ℕ) (hd : 1 ≤ d) : IsDegLe d (fun t => t) := by
  let one : Fin (d + 1) := ⟨1, by omega⟩
  refine ⟨fun k => if k = one then 1 else 0, fun t => ?_⟩
  rw [Finset.sum_eq_single one]
  · simp [one]
  · intro k _ hk; simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma isDegLe_add {d : ℕ} {f g : ℝ → ℝ} (hf : IsDegLe d f) (hg : IsDegLe d g) :
    IsDegLe d (fun t => f t + g t) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨fun k => cf k + cg k, fun t => ?_⟩
  simp only [hcf t, hcg t, add_mul, Finset.sum_add_distrib]

lemma isDegLe_smul {d : ℕ} (a : ℝ) {f : ℝ → ℝ} (hf : IsDegLe d f) :
    IsDegLe d (fun t => a * f t) := by
  obtain ⟨cf, hcf⟩ := hf
  refine ⟨fun k => a * cf k, fun t => ?_⟩
  simp only [hcf t, Finset.mul_sum, mul_assoc]

lemma isDegLe_sub {d : ℕ} {f g : ℝ → ℝ} (hf : IsDegLe d f) (hg : IsDegLe d g) :
    IsDegLe d (fun t => f t - g t) := by
  have : (fun t => f t - g t) = (fun t => f t + (-1 : ℝ) * g t) := by funext t; ring
  rw [this]
  exact isDegLe_add hf (isDegLe_smul (-1) hg)

lemma isDegLe_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {f : ℝ → ℝ} (hf : IsDegLe d₁ f) :
    IsDegLe d₂ f := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun k => if h : (k : ℕ) < d₁ + 1 then c ⟨k, h⟩ else 0, fun t => ?_⟩
  rw [hc t]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (d₂ + 1) => (k : ℕ) < d₁ + 1)]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin (d₂ + 1) => ¬((k : ℕ) < d₁ + 1)),
      (if h : (k : ℕ) < d₁ + 1 then c ⟨k, h⟩ else 0) * t ^ (k : ℕ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : ¬((k : ℕ) < d₁ + 1) := (Finset.mem_filter.mp hk).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ heq; exact Fin.ext (congr_arg (fun z : Fin (d₁ + 1) => (z : ℕ)) heq)
  · intro b _
    refine ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
  · intro k hk
    have hlt : (k : ℕ) < d₁ + 1 := (Finset.mem_filter.mp hk).2
    simp [hlt]

lemma isDegLe_mul {d₁ d₂ : ℕ} {f g : ℝ → ℝ} (hf : IsDegLe d₁ f) (hg : IsDegLe d₂ g) :
    IsDegLe (d₁ + d₂) (fun t => f t * g t) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨fun k => ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
      if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0, fun t => ?_⟩
  dsimp only
  rw [hcf t, hcg t, Finset.sum_mul_sum]
  have h1 : ∀ i : Fin (d₁ + 1), ∀ j : Fin (d₂ + 1),
      cf i * t ^ (i : ℕ) * (cg j * t ^ (j : ℕ)) =
      ∑ k : Fin (d₁ + d₂ + 1), (if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0) * t ^ (k : ℕ) := by
    intro i j
    let target : Fin (d₁ + d₂ + 1) := ⟨(i : ℕ) + (j : ℕ), by omega⟩
    rw [Finset.sum_eq_single target]
    · simp only [target, ↓reduceIte, pow_add]; ring
    · intro k _ hk
      have hne : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) := fun heq => hk (Fin.ext heq.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [h1]
  calc
    (∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₁ + d₂ + 1),
        (if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0) * t ^ (k : ℕ))
      = ∑ i : Fin (d₁ + 1), ∑ k : Fin (d₁ + d₂ + 1), ∑ j : Fin (d₂ + 1),
          (if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0) * t ^ (k : ℕ) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k : Fin (d₁ + d₂ + 1), ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
          (if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0) * t ^ (k : ℕ) :=
        Finset.sum_comm
    _ = ∑ k : Fin (d₁ + d₂ + 1),
          (∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
            if (i : ℕ) + (j : ℕ) = (k : ℕ) then cf i * cg j else 0) * t ^ (k : ℕ) :=
        Finset.sum_congr rfl (fun _ _ => by simp only [Finset.sum_mul])

lemma isDegLe_pow_add_const (k : ℕ) (a : ℝ) : IsDegLe k (fun t => (t + a) ^ k) := by
  induction k with
  | zero => simpa using isDegLe_const 0 1
  | succ m ih =>
    have h1 : IsDegLe 1 (fun t => t + a) := isDegLe_add (isDegLe_id 1 le_rfl) (isDegLe_const 1 a)
    have hmul := isDegLe_mul ih h1
    simpa [pow_succ] using hmul

lemma isDegLe_comp_add_const {d : ℕ} {f : ℝ → ℝ} (hf : IsDegLe d f) (a : ℝ) :
    IsDegLe d (fun t => f (t + a)) := by
  obtain ⟨c, hc⟩ := hf
  have hsum : ∀ (S : Finset (Fin (d + 1))),
      IsDegLe d (fun t => ∑ k ∈ S, c k * (t + a) ^ (k : ℕ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isDegLe_const d 0
    | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact isDegLe_add (isDegLe_smul (c k) (isDegLe_mono (by omega) (isDegLe_pow_add_const k a))) ih
  have h := hsum Finset.univ
  convert h using 1
  funext t
  exact hc (t + a)

def diff5R (f : ℝ → ℝ) : ℝ :=
  f 5 - 5 * f 4 + 10 * f 3 - 10 * f 2 + 5 * f 1 - f 0

lemma isDegLe_deg5_expand (f : ℝ → ℝ) (hf : IsDegLe 5 f) :
    ∃ c0 c1 c2 c3 c4 c5 : ℝ, ∀ t : ℝ,
      f t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c 0, c 1, c 2, c 3, c 4, c 5, fun t => ?_⟩
  rw [hc t, Fin.sum_univ_six]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

lemma isDegLe_deg4_expand (f : ℝ → ℝ) (hf : IsDegLe 4 f) :
    ∃ c0 c1 c2 c3 c4 : ℝ, ∀ t : ℝ,
      f t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c 0, c 1, c 2, c 3, c 4, fun t => ?_⟩
  rw [hc t, Fin.sum_univ_five]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

lemma deg5_to_deg4 (f : ℝ → ℝ) (hf : IsDegLe 5 f) (hd5 : diff5R f = 0) : IsDegLe 4 f := by
  obtain ⟨c0, c1, c2, c3, c4, c5, h⟩ := isDegLe_deg5_expand f hf
  have h120 : diff5R f = 120 * c5 := by
    unfold diff5R
    rw [h 0, h 1, h 2, h 3, h 4, h 5]
    ring
  have hc5 : c5 = 0 := by linarith
  refine ⟨fun k : Fin 5 => match k.1 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4, fun t => ?_⟩
  rw [h t, hc5, Fin.sum_univ_five]
  norm_num

lemma deg5_eq_zero_of_samples (f : ℝ → ℝ) (hf : IsDegLe 5 f)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) (h5 : f 5 = 0) :
    ∀ t : ℝ, f t = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, h⟩ := isDegLe_deg5_expand f hf
  rw [h 0] at h0; rw [h 1] at h1; rw [h 2] at h2
  rw [h 3] at h3; rw [h 4] at h4; rw [h 5] at h5
  have hc0 : c0 = 0 := by linarith
  have hc1 : c1 = 0 := by linarith
  have hc2 : c2 = 0 := by linarith
  have hc3 : c3 = 0 := by linarith
  have hc4 : c4 = 0 := by linarith
  have hc5 : c5 = 0 := by linarith
  intro t
  rw [h t, hc0, hc1, hc2, hc3, hc4, hc5]
  ring

lemma deg4_eq_zero_of_samples (f : ℝ → ℝ) (hf : IsDegLe 4 f)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) :
    ∀ t : ℝ, f t = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, h⟩ := isDegLe_deg4_expand f hf
  rw [h 0] at h0; rw [h 1] at h1; rw [h 2] at h2
  rw [h 3] at h3; rw [h 4] at h4
  have hc0 : c0 = 0 := by linarith
  have hc1 : c1 = 0 := by linarith
  have hc2 : c2 = 0 := by linarith
  have hc3 : c3 = 0 := by linarith
  have hc4 : c4 = 0 := by linarith
  intro t
  rw [h t, hc0, hc1, hc2, hc3, hc4]
  ring

/-- Falling factorial `x * (x - 1) * ... * (x - k + 1)`. -/
def fallR (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => fallR x k * (x - (k : ℝ))

lemma fallR_nonneg_nat (m k : ℕ) : 0 ≤ fallR (m : ℝ) k := by
  induction k with
  | zero => simp [fallR]
  | succ k ih =>
    simp only [fallR]
    by_cases h : m ≤ k
    · by_cases hlt : m < k
      · -- Already zero in `fallR m k`!
        have hz : ∀ j : ℕ, m < j → fallR (m : ℝ) j = 0 := by
          intro j hj
          induction j with
          | zero => omega
          | succ j' ihj =>
            simp only [fallR]
            by_cases hm : m = j'
            · subst hm; simp
            · rw [ihj (by omega), zero_mul]
        rw [hz k hlt, zero_mul]
      · have hmeq : m = k := by omega
        subst hmeq; simp
    · have hge : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      exact mul_nonneg ih (by linarith)

lemma fallR4_pos (n : ℕ) (hn : 4 ≤ n) : 0 < fallR (n : ℝ) 4 := by
  simp only [fallR, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h0 : (0 : ℝ) < (n : ℝ) - 0 := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  positivity

/-- Degree-4 hypergeometric control linear functional `24 * C_u(f)` at parameter `n`. -/
def applyTR (u : ℕ) (n : ℝ) (f : ℝ → ℝ) : ℝ :=
  let n0 : ℝ := 1
  let n1 : ℝ := fallR n 1
  let n2 : ℝ := fallR n 2
  let n3 : ℝ := fallR n 3
  let n4 : ℝ := fallR n 4
  match u with
  | 0 => 24 * n0 * f 0
  | 1 => (24 * n0 - 6 * n1) * f 0 + (6 * n1) * f 1
  | 2 => (24 * n0 - 12 * n1 + 2 * n2) * f 0 + (12 * n1 - 4 * n2) * f 1 + (2 * n2) * f 2
  | 3 => (24 * n0 - 18 * n1 + 6 * n2 - n3) * f 0 + (18 * n1 - 12 * n2 + 3 * n3) * f 1 +
         (6 * n2 - 3 * n3) * f 2 + n3 * f 3
  | _ => (24 * n0 - 24 * n1 + 12 * n2 - 4 * n3 + n4) * f 0 +
         (24 * n1 - 24 * n2 + 12 * n3 - 4 * n4) * f 1 +
         (12 * n2 - 12 * n3 + 6 * n4) * f 2 +
         (4 * n3 - 4 * n4) * f 3 + n4 * f 4

/-- Exact univariate degree-4 hypergeometric identity:
`24 * (n)_4 * f(i) = ∑_{u=0}^4 C(4, u) * (i)_u * (n - i)_{4 - u} * (24 * C_u(f))`. -/
lemma hypergeom_deg4_identity (n i : ℝ) (f : ℝ → ℝ) (hf : IsDegLe 4 f) :
    24 * fallR n 4 * f i =
      ∑ u ∈ Finset.range 5,
        (Nat.choose 4 u : ℝ) * fallR i u * fallR (n - i) (4 - u) * applyTR u n f := by
  obtain ⟨c0, c1, c2, c3, c4, h⟩ := isDegLe_deg4_expand f hf
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose, applyTR, fallR, h 0, h 1, h 2, h 3, h 4, h i]
  norm_num
  simp only [fallR]
  ring

lemma isDegLe_applyTR (u : ℕ) (n : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ i : ℝ, IsDegLe 4 (fun j => F i j)) :
    IsDegLe 4 (fun j => applyTR u n (fun i => F i j)) := by
  unfold applyTR
  dsimp only
  match u with
  | 0 => exact isDegLe_smul _ (hF 0)
  | 1 => exact isDegLe_add (isDegLe_smul _ (hF 0)) (isDegLe_smul _ (hF 1))
  | 2 =>
    exact isDegLe_add (isDegLe_add (isDegLe_smul _ (hF 0)) (isDegLe_smul _ (hF 1)))
      (isDegLe_smul _ (hF 2))
  | 3 =>
    exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_smul _ (hF 0)) (isDegLe_smul _ (hF 1)))
      (isDegLe_smul _ (hF 2))) (isDegLe_smul _ (hF 3))
  | _ + 4 =>
    exact isDegLe_add (isDegLe_add (isDegLe_add
      (isDegLe_add (isDegLe_smul _ (hF 0)) (isDegLe_smul _ (hF 1)))
      (isDegLe_smul _ (hF 2))) (isDegLe_smul _ (hF 3))) (isDegLe_smul _ (hF 4))

/-- Bivariate degree-5 -> degree-4 hypergeometric nonnegativity theorem:
if `F(i, j)` has individual degree `≤ 5` in `i` and `j`, all 5th forward differences vanish,
and all 25 hypergeometric controls `(u, v) ∈ {0..4}²` are nonnegative at `n ≥ 4`,
then `F(i, j) ≥ 0` for all integers `0 ≤ i ≤ n`, `0 ≤ j ≤ n`. -/
lemma bivariate_hypergeom_nonneg (n : ℕ) (hn : 4 ≤ n) (F : ℝ → ℝ → ℝ)
    (hi5 : ∀ j : ℝ, IsDegLe 5 (fun i => F i j))
    (hj5 : ∀ i : ℝ, IsDegLe 5 (fun j => F i j))
    (hd5i : ∀ j ∈ Finset.range 6, diff5R (fun i => F i (j : ℝ)) = 0)
    (hd5j : ∀ i ∈ Finset.range 5, diff5R (fun j => F (i : ℝ) j) = 0)
    (hctrl : ∀ u ∈ Finset.range 5, ∀ v ∈ Finset.range 5,
      0 ≤ applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => F i j))) :
    ∀ i j : ℕ, i ≤ n → j ≤ n → 0 ≤ F (i : ℝ) (j : ℝ) := by
  -- Step 1: `j ↦ diff5R (fun i => F i j)` has degree `≤ 5` and vanishes at `0..5`, so vanishes identically.
  have hd5i_deg : IsDegLe 5 (fun j => diff5R (fun i => F i j)) := by
    unfold diff5R
    exact isDegLe_sub (isDegLe_add (isDegLe_sub (isDegLe_add (isDegLe_sub
      (hj5 5) (isDegLe_smul 5 (hj5 4))) (isDegLe_smul 10 (hj5 3)))
      (isDegLe_smul 10 (hj5 2))) (isDegLe_smul 5 (hj5 1))) (hj5 0)
  have hd5i_all : ∀ j : ℝ, diff5R (fun i => F i j) = 0 :=
    deg5_eq_zero_of_samples _ hd5i_deg
      (by simpa using hd5i 0 (by decide))
      (by simpa using hd5i 1 (by decide))
      (by simpa using hd5i 2 (by decide))
      (by simpa using hd5i 3 (by decide))
      (by simpa using hd5i 4 (by decide))
      (by simpa using hd5i 5 (by decide))
  have hi4 : ∀ j : ℝ, IsDegLe 4 (fun i => F i j) := fun j => deg5_to_deg4 _ (hi5 j) (hd5i_all j)
  -- Step 2: `i ↦ diff5R (fun j => F i j)` has degree `≤ 4` and vanishes at `0..4`, so vanishes identically.
  have hd5j_deg : IsDegLe 4 (fun i => diff5R (fun j => F i j)) := by
    unfold diff5R
    exact isDegLe_sub (isDegLe_add (isDegLe_sub (isDegLe_add (isDegLe_sub
      (hi4 5) (isDegLe_smul 5 (hi4 4))) (isDegLe_smul 10 (hi4 3)))
      (isDegLe_smul 10 (hi4 2))) (isDegLe_smul 5 (hi4 1))) (hi4 0)
  have hd5j_all : ∀ i : ℝ, diff5R (fun j => F i j) = 0 :=
    deg4_eq_zero_of_samples _ hd5j_deg
      (by simpa using hd5j 0 (by decide))
      (by simpa using hd5j 1 (by decide))
      (by simpa using hd5j 2 (by decide))
      (by simpa using hd5j 3 (by decide))
      (by simpa using hd5j 4 (by decide))
  have hj4 : ∀ i : ℝ, IsDegLe 4 (fun j => F i j) := fun i => deg5_to_deg4 _ (hj5 i) (hd5j_all i)
  -- Step 3: Apply the degree-4 hypergeometric identity in `i` and then in `j`.
  intro i j hi hj
  have hfac_pos : 0 < 24 * fallR (n : ℝ) 4 := by
    have := fallR4_pos n hn; positivity
  have h1 := hypergeom_deg4_identity (n : ℝ) (i : ℝ) (fun t => F t (j : ℝ)) (hi4 (j : ℝ))
  have h2 : (24 * fallR (n : ℝ) 4) * (24 * fallR (n : ℝ) 4 * F (i : ℝ) (j : ℝ)) =
      ∑ u ∈ Finset.range 5,
        (Nat.choose 4 u : ℝ) * fallR (i : ℝ) u * fallR ((n : ℝ) - (i : ℝ)) (4 - u) *
        (∑ v ∈ Finset.range 5,
          (Nat.choose 4 v : ℝ) * fallR (j : ℝ) v * fallR ((n : ℝ) - (j : ℝ)) (4 - v) *
          applyTR v (n : ℝ) (fun s => applyTR u (n : ℝ) (fun t => F t s))) := by
    rw [h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hj_u := hypergeom_deg4_identity (n : ℝ) (j : ℝ)
      (fun s => applyTR u (n : ℝ) (fun t => F t s)) (isDegLe_applyTR u (n : ℝ) F hj4)
    rw [← hj_u]
    ring
  have hsum_nonneg : 0 ≤ (24 * fallR (n : ℝ) 4) * (24 * fallR (n : ℝ) 4 * F (i : ℝ) (j : ℝ)) := by
    rw [h2]
    apply Finset.sum_nonneg
    intro u hu
    have hni : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
    have hnj : (n : ℝ) - (j : ℝ) = ((n - j : ℕ) : ℝ) := (Nat.cast_sub hj).symm
    have hwu : 0 ≤ (Nat.choose 4 u : ℝ) * fallR (i : ℝ) u * fallR ((n : ℝ) - (i : ℝ)) (4 - u) := by
      rw [hni]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fallR_nonneg_nat i u))
        (fallR_nonneg_nat (n - i) (4 - u))
    apply mul_nonneg hwu
    apply Finset.sum_nonneg
    intro v hv
    have hwv : 0 ≤ (Nat.choose 4 v : ℝ) * fallR (j : ℝ) v * fallR ((n : ℝ) - (j : ℝ)) (4 - v) := by
      rw [hnj]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fallR_nonneg_nat j v))
        (fallR_nonneg_nat (n - j) (4 - v))
    exact mul_nonneg hwv (hctrl u hu v hv)
  have hsq_pos : 0 < (24 * fallR (n : ℝ) 4) * (24 * fallR (n : ℝ) 4) := mul_pos hfac_pos hfac_pos
  have hmul : 0 ≤ ((24 * fallR (n : ℝ) 4) * (24 * fallR (n : ℝ) 4)) * F (i : ℝ) (j : ℝ) := by
    linarith
  nlinarith

/-! ### Section 9: Verified exact rational certificates for `n = 2` (`ℓ_6`) and `n = 3` (`ℓ_8`) -/

def lexLe4 (i j a b i' j' a' b' : ℕ) : Bool :=
  if i != i' then decide (i < i')
  else if j != j' then decide (j < j')
  else if a != a' then decide (a < a')
  else decide (b ≤ b')

def Q2 : UPoly := [3897682103615040000, 33130297880727840000, 137028101310237326560, 365104802212223149200, 699535842373252968556, 1019464879971582159414, 1166654375586925719726, 1067972157263091956579, 789886669643801509059, 473773786113310938954, 230067552926791714660, 89813161983803776723, 27808260561238113819, 6679369885326693402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]

def P2 (i j a b : ℕ) : UPoly :=
  let (i', j', a', b') := if lexLe4 i j a b j i b a then (i, j, a, b) else (j, i, b, a)
  match i', j', a', b' with
  | 0, 0, 0, 0 => []
  | 2, 2, 1, 1 => Q2
  | 0, 0, 0, 1 => [779536420723008000, 8444977891165920000, 42974997219614192096, 136577150866510302544, 303900822498276481764, 502891190034184020044, 641346107736958801400, 644274485075285194248, 516384035810821678816, 332219620414898469376, 171604154543316793224, 70771999648238947720, 23019603839021880732, 5781330136703839092, 1082640126575191392, 142441448005000800, 11755498213202400, 458178529536000]
  | 0, 1, 0, 0 => [584652315542256000, 6483644268513480000, 33770499605828780712, 109807166160359188668, 249827796536247061743, 422350976980095929232, 549724997329574041992, 562978415223997380636, 459462541015298069742, 300637718734826845140, 157755497579636439792, 66020748183008762592, 21768928505788360539, 5537109282684979644, 1049275582899333192, 139592412379060200, 11640953580818400, 458178529536000]
  | 0, 0, 1, 1 => [1559072841446016000, 16022471662860595200, 77456428232163788992, 234222054957067622208, 496757472090324836152, 784927849454571428544, 957566137273082853312, 921762077648390935736, 709087246495800827880, 438514603320312610824, 218027785622743795864, 86657035844027567992, 27194046396690682464, 6595678900556910552, 1193839687861542792, 151935987451618800, 12137313654482400, 458178529536000]
  | 0, 1, 0, 1 => [1364188736265264000, 14238032843372222400, 69871226399803493768, 214339192717905420772, 460764031928424128715, 737195313640548516704, 909596274323537076284, 884513613778198515474, 686529550242393010834, 427849534706753578822, 214120126438187103264, 85566693676059510874, 26969675233249957491, 6563525752594624602, 1190970506333683692, 151815827886274800, 12137313654482400, 458178529536000]
  | 0, 1, 1, 0 => [1364188736265264000, 14234035220701848000, 69835026265789800008, 214187737161677284036, 460375700177787933927, 736513156457850161984, 908727273173570272094, 883685275764696797142, 685929083829561579148, 427516752163011135694, 213979754963384560674, 85522314568491263614, 26959473203248591629, 6561912883322559402, 1190813450655960792, 151808715637858800, 12137313654482400, 458178529536000]
  | 0, 2, 0, 0 => [1169304631084512000, 12420113934019464000, 62000029019459971344, 193331379542548370724, 422066596402726677582, 685019809637414021829, 856340243596458456711, 842562501411425312883, 660790135954268262951, 415537327322431650669, 209562444761662603689, 84283639408335507621, 26703634277305809159, 6525152376474853602, 1187526692397560292, 151670837839618800, 12137313654482400, 458178529536000]
  | 1, 1, 0, 0 => [1169304631084512000, 12419364379768768800, 61993638083217201744, 193306306290078350826, 422006577969200484876, 684921876715803337995, 856225078851967993005, 842461996019026162953, 660724187966234671173, 415504781346550071423, 209550512757071316435, 84280481022615711225, 26703062820044590299, 6525089049573590202, 1187523447309896292, 151670837839618800, 12137313654482400, 458178529536000]
  | 0, 1, 1, 1 => [2143725156988272000, 21120939676089345600, 98219033478347236264, 286693127778802164684, 588928886462626559467, 904283929647560261604, 1075375079232187059186, 1012068830119116035978, 763307902038810089436, 464015184956363955354, 227344927296262703314, 89253671317350125746, 27728242841619726009, 6672244028517670602, 1200674230865546292, 152222349032578800, 12137313654482400, 458178529536000]
  | 0, 2, 0, 1 => [1948841051807520000, 19483913192571028800, 91864164672775533680, 271564978633690946404, 564228968570686854906, 874994636209075739285, 1049336936943773602367, 994423307582527671339, 754139821248289190791, 460377705478871088373, 226259154771706583745, 89017014992099328877, 27692604298788984699, 6668921683068157002, 1200529427983322292, 152222349032578800, 12137313654482400, 458178529536000]
  | 0, 2, 1, 0 => [1948841051807520000, 19475917947230280000, 91800202710049543280, 271329163976680442212, 563697600319318157562, 874177032272941776449, 1048428831290730327623, 993673724527627206519, 753674065027243454479, 460159830431034784369, 226183377274355885529, 88997971832713558273, 27689330652888746259, 6668576728238444802, 1200512603980490292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 1, 0, 1 => [1948841051807520000, 19479166015649959200, 91826187257406976880, 271424985974687735050, 563913624726614119428, 874509682915702232363, 1048798714757208787649, 993979501383759812049, 753864440678980185697, 460249117570162649575, 226214535390358798863, 89005835250114541489, 27690689654293330119, 6668720885405486802, 1200519692720330292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 2, 0, 0 => [1753956946626768000, 17807909888016561600, 85197481298914627896, 255292082194513281924, 536972574565343082945, 841826619867183490071, 1019073083852007914778, 973374388375713656505, 742918994822368598196, 455812784375109141867, 224863355595787010106, 88705837819518442263, 27644772682695123819, 6664382796697089402, 1200328766916170292, 152222349032578800, 12137313654482400, 458178529536000]
  | 0, 2, 1, 1 => [2728377472530528000, 25672233086310600000, 114724465407595147216, 323722269407739469764, 646424293592667769990, 969711573655628371041, 1131683419646598972543, 1049312538951873382595, 782334267582944639811, 471485235370385348337, 229563210335769749401, 89736658858687241053, 27801104585047804539, 6679058275263856602, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 1, 1, 1 => [2728377472530528000, 25671483532059904800, 114718863475826793616, 323703113688827569866, 646384584416715180124, 969655901649281285667, 1131627738252060888837, 1049271770286035343605, 782312243632968501633, 471476523568997772831, 229560750328918823107, 89736188376716446357, 27801049894848908919, 6679055354684959002, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 2, 0, 1 => [2533493367349776000, 24177122207590574400, 109435732272313487192, 312291199477363331452, 629570936493254109009, 951806178889411764635, 1117577147949653151008, 1040967821080621037571, 778627581286098593704, 470264250189935771251, 229273346578983566160, 89689703218566412273, 27796453760739743019, 6678845627637192402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 2, 1, 0 => [2533493367349776000, 24173124584920200000, 109407970443601190552, 312203031210895673116, 629401235832724570293, 951585266564372751983, 1117371884094317723318, 1040828030655013756521, 778557196144052694868, 470238225389024884855, 229266451883301536898, 89688460656485453563, 27796316987482103619, 6678838674850533402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 2, 2, 0, 0 => [2338609262169024000, 22648531239006163200, 103897313247184884768, 300007501046814480528, 610952943865092231156, 931433431248896603550, 1101013813831591116318, 1030835257658741331147, 773962754677985420835, 468667802418429003258, 228878540095629441420, 89622885360565678323, 27789516989094017019, 6678511979026533402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 1, 2, 1, 1 => [3313029788072784000, 29674852785022968000, 127483195086877409848, 348828211938034147188, 680474192846992093405, 1003333342040110702815, 1156550600321611399836, 1063258352987319076649, 788262606774376310688, 473371185394820791239, 229999446804257483848, 89806108074978149443, 27807922500691389219, 6679369885326693402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | 2, 2, 0, 1 => [3118145682892032000, 28323156619602624000, 123155797130948766464, 340369575632785530304, 669231361678786712328, 992630761944152940350, 1149070789775779048238, 1059392774091923632083, 786796918052292216751, 472973663101882022530, 229926258745299663900, 89797896765625103923, 27807497992566449019, 6679369885326693402, 1200972196641290292, 152222349032578800, 12137313654482400, 458178529536000]
  | _, _, _, _ => []

def num0_2 : UPoly := [1, 5, 10, 10, 5, 1]
def den0_2 : UPoly := [6, 15, 20, 15, 6, 1]

lemma ok_Q2_nn : uAllNonneg Q2 = true := by decide
lemma ok_Q2_pos : uHasPos Q2 = true := by decide
lemma ok_n2_states :
    ((List.range 3).all fun i => (List.range 3).all fun j =>
      (List.range 2).all fun a => (List.range 2).all fun b =>
        if (i == 0 && j == 0 && a == 0 && b == 0) || (i == 2 && j == 2 && a == 1 && b == 1)
        then true else checkStateN 2 P2 i j a b) = true := by decide
lemma ok_n2_gap_nn :
    uAllNonneg (uSub (uMul num0_2 (uScale 3 Q2))
      (uMul (uAdd (uScale 2 (P2 1 0 0 0)) (P2 0 0 1 0)) den0_2)) = true := by decide
lemma ok_n2_gap_pos :
    uHasPos (uSub (uMul num0_2 (uScale 3 Q2))
      (uMul (uAdd (uScale 2 (P2 1 0 0 0)) (P2 0 0 1 0)) den0_2)) = true := by decide

lemma suppressor_n2 (r : ℝ) (hr : 1 < r) (x : Finset (EllVertex 2) → ℝ)
    (hx : IsFixationProb (ellGraph 2) r x) :
    uniformFixProb x < wellMixedFixProb (2 * 2 + 2) r := by
  apply suppressor_of_exact_solution 2 (by omega) r hr Q2 num0_2 den0_2 P2
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ok_Q2_nn
  · exact ok_Q2_pos
  · simp [num0_2, evalU]; ring
  · simp [den0_2, evalU]; ring
  · intro i j a b hi hj ha hb h0 h1
    have hst := ok_n2_states
    rw [List.all_eq_true] at hst
    have hst1 := hst i (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst1
    have hst2 := hst1 j (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst2
    have hst3 := hst2 a (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst3
    have hst4 := hst3 b (List.mem_range.mpr (by omega))
    have hcond : ((i == 0 && j == 0 && a == 0 && b == 0) || (i == 2 && j == 2 && a == 1 && b == 1)) = false := by
      cases h : ((i == 0 && j == 0 && a == 0 && b == 0) || (i == 2 && j == 2 && a == 1 && b == 1))
      · rfl
      · exfalso
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        · exact h0 ⟨rfl, rfl, rfl, rfl⟩
        · exact h1 ⟨rfl, rfl, rfl, rfl⟩
    rw [hcond] at hst4
    simpa using hst4
  · exact ok_n2_gap_nn
  · exact ok_n2_gap_pos
  · exact hx

def Q3 : UPoly := [282841000461021354318784870312452192000, 4384035507145830991941165489843008976000, 33599413825683495030800174064390650605260, 169348926204337931030868025920046283016270, 629815408575813373789200122527154260245570, 1838342100677907502347770696125255382866185, 4374106978763010689073811563285895190345925, 8700813600004096182917599078731738734476650, 14726816205599118837786337104439681170967518, 21482606904497868160327724300313235847734182, 27264029825789229747854059415559827860026660, 30315366117987845603285090998132121098601523, 29686140545334592013015802601394671761710103, 25696834206725491892094806275461311820543207, 19712082556076942576983218861241192328903085, 13419837136384375081062336781622086375096848, 8112232991299176067540867048948278131304204, 4352377213199689719637459523226442144913832, 2069731716267450324811804705490296247959494, 870324746947317646163631085451622163954869, 322500003346165572929950094832538171501101, 104811337833753620908904956932079444467954, 29689260568410452052572476083560413040904, 7270221575782334073549199645206884652960, 1522649673295468842981833674714198963296, 268905518193703253996958474837364685568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]

def P3 (i j a b : ℕ) : UPoly :=
  let (i', j', a', b') := if lexLe4 i j a b j i b a then (i, j, a, b) else (j, i, b, a)
  match i', j', a', b' with
  | 0, 0, 0, 0 => []
  | 3, 3, 1, 1 => Q3
  | 0, 0, 0, 1 => [47140166743503559053130811718742032000, 881896570758995786179810052862129696000, 7991981966097197715471576160861851882210, 46742625147626898938750936255956361029170, 198321888651398558167022552359224566753445, 650470388437825340215249856416526228281410, 1716035255032975855931043110476724594563125, 3740690214558762926027858775943896300783030, 6868170493273865341450366989807006190447128, 10773111134851564264091051179196181520957932, 14590598750791152835485431918797596595632825, 17200394123121679261304744150145050449540548, 17757361056905545841931058074320552564667210, 16126705840576505461464464593657011502621830, 12924606790662116938699343798140112586863655, 9159457805277904270619309179531670384695230, 5745444439645527899223804457609988721063864, 3189817890928960442245348111111330823983920, 1565852578982999089106263279685362686953601, 678235501310108559176418578728906043665134, 258381407223726082831763041052383329313665, 86185018426917018063407359027917752946684, 25017927804590083614332072501727656141640, 6269467717881762616906947794011702096584, 1342066393038932401653924715209445382016, 241977215989344774386532136945063449600, 36053816509559828341099630308473088768, 4322073173826640486391276167262799360, 400723397581442479238174361973217280, 26972163154929321856425566029824000, 1172875107996919283439075360768000, 24738882490463289982215782400000]
  | 0, 1, 0, 0 => [31426777829002372702087207812494688000, 600446135688638253662002492629876384000, 5555145950274512903797789290327446428140, 33154549160988587546926481727040313879880, 143471609773008818461938856512299765609730, 479668167412143503486316203397781803902490, 1289115680343049951805899698250949509478550, 2860820533079370121565614809510733890658050, 5343988458665892269726166652700190476531232, 8522355818538496637050458107495917616767728, 11727203629217475380513627030906311692289950, 14037027237634605904337198516856476243203062, 14704487353172467680620057998224881861552880, 13541920522086366505151937991396790996465520, 10999027663391538183386770749846142548207510, 7895148152700979127425072010537126250770190, 5013390942701301721551872898609685175872536, 2816229532421766663158418133348471111880040, 1398095712690686864971602167778706068267174, 612142639575110195892420512444763082909746, 235631699032073006182739034364885937678070, 79383505253244438027493094050104067777566, 23265495514765910184940314400425580390500, 5884378422016842440712424971756163062336, 1270892070637889496687108080199347441184, 231120419267037622735947913239452523840, 34722954556372266994463877058499995392, 4196033372653025250559932214582279680, 392066335400250232833713633892833280, 26588366041054781117817919162368000, 1164628813833431520111670099968000, 24738882490463289982215782400000]
  | 0, 0, 1, 1 => [94280333487007118106261623437484064000, 1706919017039841260699648123444125200000, 14981830522363455339956379481080018372420, 84938308911583696451708598606780022612830, 349636211063887540568147432258130930154230, 1113547811647310183479924327015478992460085, 2855118149585095071091564022087350429833465, 6054016162080466437210931967975799419244570, 10821739644492502011313219702953867223116246, 16539460062619571062199087277970549577031606, 21843629344359163545100840317505878865510776, 25130111004102801021289249571595044971321455, 25337038030266886612832559015580622050778463, 22487703632586325511744587148660684390681067, 17624738833573019158313205967315912196103993, 12222168698764890529087769313761744772691032, 7506307008894542024755459432755575139039876, 4082518976454591759989567054136098946026928, 1964235090449590251445957833336283927920234, 834276683990355526332306870211418726978865, 311796740031520964160671029469939476370049, 102071494623993572821366330128629026401834, 29090883222647806929636032439781280353560, 7160268250261912455276852102538676501088, 1505969988487011592152757174166724164448, 266871574490838064648989801130443863808, 39092935680620069009342908871773467648, 4608763792231868274342460197870443520, 420340628299806026578696517455841280, 27838717643555417273981396428800000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 1, 0, 1 => [78566944572505931755218019531236720000, 1441645492680872855133209937144852192000, 12819258009423483995654871973840927270350, 73596130145186493218171088141919703978910, 306620270246422262083264105415909115562335, 987845146739969034625658376277081531894110, 2560642312509939997976612573689701019030545, 5485970424282620801228950054127306525854680, 9902095743910426080684334066371014105445720, 15272324326071019966291172344521278764003008, 20342191136584177466196261173109212506236699, 23588280035600623068698687772592392724590936, 23957038249884660366172837071957074851653312, 21406842899716842791626609024256253260200728, 16882033243876989123938548257621159250381887, 11773874845208306863305306465113669440126848, 7268614018448653077761573259846091451372172, 3971944984796580558194302780596440737653192, 1919216865100970568902267390993719005901383, 818298818453299595391638764438311126955698, 306880658808247179953373803095338631880061, 100770182267689126976248302840124396489794, 28797547896696632291402224178327036184480, 7104730026844352172185789162563824611520, 1497302434505865571739429139372017186784, 265785739195232218433796475346668695552, 38987950589047702324701274632447333888, 4601409005010250837116087145915345920, 420008347604744162654302349930465280, 27831447884227079377363815475200000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 1, 1, 0 => [78566944572505931755218019531236720000, 1441181970883984914532884167118119232000, 12811488876645139673069069310299607430350, 73533371600901923742687327331524254657610, 306294840219796339450774174826059234915335, 986627919697715854110427394902398038716560, 2557143876502604317230293291241532163448495, 5477934142839952766981955901090572928865730, 9886944968364334323132178509733685154256320, 15248436996519899509400843944479977841922968, 20310261340030241126453803325007256644956019, 23551728153377765198259095614078183181739786, 23920935323421549039637481217770056449217902, 21375909837482301573819683853750571016246148, 16858958691506112249376308157474701362287857, 11758857045934530196910823553732080641760138, 7260079507525981660400914954762888882289472, 3967712377891055324747455078830527494038432, 1917388528505489572648892273342446022303403, 817613271974897142612921114249706997344788, 306658676463583276804021650078097082086491, 100708556023825553991249497536226452923444, 28783023736444760023219560193795232008980, 7101862836816114887360152781248924154220, 1496837045204380256574695232938252651664, 265725237895278992827985427459468796512, 38981892579922906768305682734008930688, 4600970294632314823703138699182417920, 419987892797163477637738705790945280, 27830986742777147495861953996800000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 2, 0, 0 => [62853555658004745404174415624989376000, 1171968511251469013863676935591616064000, 10584893783131004372935490436782469176280, 61689944283761555730541791066167728874640, 260760023176146897480410385277775198316540, 851794385980896379689677827100005507734060, 2237228974279297807034789749780806243150360, 4853220688572923710736283226569925899286140, 8863642953196293078442053723710884023757404, 13822621566945397544402165608576084666395480, 18602717722735178904791550371661434738279052, 21780416497671205044338696624009902903955772, 22320253451065282455890555180383113067117836, 20110753929118888218418893387482849680978944, 15982102389487757585519391064694019963775956, 11225262523041073913547445763981920956995844, 6974969290779667946479477261873414711253988, 3834108013967654466877187571177846844793256, 1862615896152884962410771347619959747757372, 798045069735923552687995568432857724090916, 300600105342733229519303287352044096110168, 99095215899577241263056339782713947834324, 28417271059234095738112514766888584804340, 7032233906409884248094937333351747069072, 1485913242410815819313813381245391839200, 264349823072651761422163683734737410816, 38848260878275988100165073209976520448, 4591564629146109490750395235121525760, 419561025910384523410234494979246080, 27821606583166180165077030512640000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 1, 0, 0 => [62853555658004745404174415624989376000, 1171906708345217288450300166254718336000, 10583884325552761776569021310124744568280, 61682007649650346336293390092644447003800, 260720019622721685107858293414113646155300, 851649152373734599325970631618392714805320, 2236824457289828071487508483313325164929120, 4852321770394646060398449759310474455183780, 8862006722961485153168488238941806819216624, 13820136401525759609772772155869487453793208, 18599525676618597639509968195196803137754116, 21776915200961354911870465374503044421739448, 22316950518207052754277497167368415981673188, 20108061060174461542956246049252892357356372, 15980198987860639390311932662489232986408488, 11224094337128863678940232754412174644198212, 6974346732429037195335806418645622014144840, 3833820333817634523371613032010692870060448, 1862500977190884078436069597368933661927580, 798005574642819736228406877529102961212824, 300588508001418068064643364179630145185984, 99092334097727353250608809690582307157068, 28416673026283337484965943038846914041280, 7032132143375678242548817297197751318512, 1485899408652006915491409736768482606144, 264348378013751188734196147234949664768, 38848151943163362613580745698190733056, 4591559352668060471463959756715832320, 419560902563038323765828494986414080, 27821606583166180165077030512640000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 1, 1, 1 => [125707111316009490808348831249978752000, 2225507203398069204344119629352960848000, 19123141373516065812635110188649960384560, 106260787236402284321001642799759188323130, 429189947680728274299604307997756006711120, 1342712357170126011924917098341822425355645, 3385342200430358719420251858501424220451465, 7066009409583005129670959592916327707600930, 12445459164469054432095093886777912956539298, 18759973161155023173489237159996082547657670, 24458469974869051906887629367952534074803346, 27801748294246993832825464135448386109882823, 27718518722363587648564011745900660569624597, 24346888135162837842866549455009761130541091, 18898975692937108306933818440417368529070861, 12989739101725458886112796930147004698388032, 7912644985433316418084868466467372825326884, 4271315056932904911822970649107480007768592, 2041027350949004541172350607465517026822992, 861511878611105881376506290403860750285261, 320171767282633863335743601555868217767909, 104287451504265043484933072109841133974074, 29590229954414818476271930417271588922600, 7254788540081667467554223664066350868384, 1520718762299309373541273918610568985440, 268719039679535810102111499476852652288, 39271549939295817335050062900898265088, 4621276612492938473936095522484075520, 420905961850978191878742629830625280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 2, 0, 1 => [109993722401508304457305227343731408000, 1972470654476942430626281771759437984000, 17157900035879063772052098271875380546490, 96454539468828012956259366281616291217530, 393860537427073315312348900612234831434825, 1244803646132480623892185757737680719594490, 3168226382476308830254763489128219697801325, 6670363611427182355949120070603510258092070, 11841708985538040898127919976290127338883452, 17977773063317094784389578407386246094008828, 23589302315417103783051493431719619631653021, 26967167800120219801242143791995432722230404, 27022286948962659526666182741881130600299550, 23840424222702529941383792241446409944352894, 18577029088891420913427379525659064153935747, 12810765844079855903083373990146344334666422, 7825688178706276709704303501540921761307380, 4234462284903935077732004072505547318389840, 2027451293559379656517286394290287714995813, 857187242903731331449463427566764756535478, 318989199729631567074664588559403243422889, 104012614159491118384577834071227315322524, 29536672514475686062556694919148159635860, 7246198977366790165096707198284469666576, 1519614473178552487424580325477865056704, 268609607539511747268239651351842979328, 39263701424039182970860192891215418368, 4620913981079081240058685051888696320, 420897855921367271616458464972769280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 2, 1, 0 => [109993722401508304457305227343731408000, 1971543610883166549425630231705972064000, 17143178076147400340461409057933066306490, 96341906161095234620547389748747572526930, 393307636597813022229623655698154787697625, 1242847079262406709901700711706596584226590, 3162910232826201583145589961829143661985225, 6658830156059498242771799321233447167307530, 11821197355131153906753179385440846042936412, 17947311147308082105701701062824896016685108, 23551016338486114477588546626939204046424781, 26926044807232881924099491957602523291090424, 26984272150577006614006625044414583788943130, 23810031200013946378141189714136716717331574, 18555947602548419135411111976701244275072967, 12798060104567079410664101453130003535654482, 7819034074709965865041117707578766417933900, 4231438542418089962786615055181588828492680, 2026262640248757494865600392716224561022893, 856784954619178211735919866204447230622298, 318872791499356925815800752287760557820709, 103984089677920072877630608610214708586704, 29530831336280633443730996972333151645180, 7245217512009673740606308881288358039136, 1519482642697545614684812872418904803584, 268595992309734741199775683611093234048, 39262686029030380925675041295007541248, 4620865296331295031278573723026897920, 420896728714111849889001241006049280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 3, 0, 0 => [94280333487007118106261623437484064000, 1714567126688492280605023328885219040000, 15116356904561620128476577593360920596420, 86072494793422147225057789647484786604280, 355745380550304099419084296663143712166430, 1137185802213918335483640146757353605460310, 2925143691833405916962065038616418784989070, 6219291846702087144526239933355726953015150, 11141012420658268250066524630368882205507116, 17054005041926639745723799991034220501189416, 22545200679084906964237934125830232095396666, 25947853225380997159051331323438984988101890, 26158139191271892798856854881299458977722668, 23201926736620331900832132843196714722914592, 18164983860230274226765523092006053502719258, 12578348980059401752461238860158551937998002, 7711171992021064328924466883583337655113036, 4185271587894564457820503582095940609725648, 2009094144419936282819525839256407668386514, 851266507639643624820100898004458613402630, 317350755193589807155044982772333403957054, 103627439165845444912818310910232742700754, 29460781699045270473119319128701925697480, 7233897623265245056770604276198907088288, 1518016689982321746017779143926798851008, 268449692666032925878491158606691038208, 39252121390697657699470472356033029888, 4620373914937782904029256146313374720, 420885673525998924106290438328289280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 1, 0, 1 => [109993722401508304457305227343731408000, 1971945329773802764612579232395807296000, 17149564462390526157401521323063856130490, 96390820691900312487862162254118975563390, 393548024807148443627314575939181307339025, 1243698743677776231177701550462415797202200, 3165227050788356206753770694601109064085655, 6663862710152474674120809217249340720384520, 11830158791003662592434304123214799043768652, 17960637097187355003781171900501258312749656, 23567787403567928530986603165933956989620157, 26944083432988970689913103206666385245888394, 27000971082067086240185983886019895501675432, 23823401715935263118204380101989307331681350, 18565235904663126520875562255939074549943713, 12803666966299452494359016494072647688569684, 7821975240101763858748739209016608084626840, 4232777327191328748553892608784350050761172, 2026789850779720657917884474236374523042649, 856963708853434030901595136110092413436380, 318924614185394419063031521813440986432643, 103996812931222275666645422373654452361334, 29533442002478113874410344472476929892600, 7245657075652377521133277707483253227456, 1519541810148113197583567527010295712608, 268602116311872923381518135633412979456, 39263143760280592761257255416043962368, 4620887292867554430663380149549317120, 420897239184636273394428465008609280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 2, 0, 0 => [94280333487007118106261623437484064000, 1714443520875988829778269790211423584000, 15114433089462994971052800943619274132420, 86058091012878098844088791418252190454600, 355676295246179943070445854156864441018830, 1136947331950347000550111109336709236538030, 2924512799814393143046081802522823424052590, 6217961745864496217487869078768956931193870, 11138718608948073697565217265012582191960756, 17050709626220714444550671039086179836081992, 22541204661447454339480779734037305315272938, 25943724675962541429878077564201449820704410, 26154480696156508396561082697538664911835852, 23199133817190927812364428905787809174836824, 18163142408848365103972906524292001386989330, 12577299533236210237117001582160019132604226, 7710655462986498043904017048439325899649876, 4185052579917886760447742296091383089257792, 2009014503037770308707559435564531873559346, 851241832564171405380147507462364503913134, 317344302314268197582627083687941814441502, 103626033191673413810803006608707470435634, 29460531058251314760936731969375544268640, 7233862001158231277095852353172425503328, 1518012807195663941631134908444540519296, 268449387798268311657192352642631215104, 39252106036674254968120610141004811008, 4620373542348660518948150656663710720, 420885673525998924106290438328289280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 2, 1, 1 => [157133889145011863510436039062473440000, 2715171629630489654528263085593659792000, 22813398614170309925982706123343407292700, 124180112444533060173621836966574318932310, 492195489581589144674941840665594325053330, 1513598649667697688268287945556298436216165, 3757218294642034849563343675778870292260445, 7732745578620160091702332422524290406235150, 13448907168331934682868140488910903665092710, 20045007594136109194997005023499526417816478, 25872769220469973100239199468252674342381740, 29149271742475617241710523387547354948404167, 28835762702946961040355525791567887372725831, 25155744893234666204093702891996378318713143, 19411304814742609704625871112633676727586189, 13273808252338261449114689157123005194573308, 8050417063072350226446850780449185734198356, 4329636834721462078559509522217281200703728, 2062498614344309407401981545096490128811006, 868349820839726718676110914424046690211817, 322041673443124946496607018712963084225181, 104722141513471496180690852559251133776262, 29674972215777722205552332817929645809152, 7268386543373046252173359848842650346688, 1522467986390168716433994631473839724576, 268892497014518689714328573416434409728, 39283999155128946311826164963349792768, 4621852244559168719108317022035000320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 3, 0, 1 => [141420500230510677159392435156226096000, 2474372056147204512659025556705887072000, 21035021451456082765726729208961064062630, 115750227628859543974667430464670800565030, 463378790548671433385098452367496034159315, 1437934327226813313413240682211977402624150, 3598516062889911201637971857350673330811705, 7459747881390577001423036491111282184530920, 13056550434860858499157943964350561096827824, 19567493400223127537979962055306545964908952, 25375786035408143187929795696360943209445831, 28703780011042982968199207691729771729220632, 28490107813551972700170819462346799958586524, 24922863055831321498962188754907286979459048, 19274842102293351739281715420103542002119655, 13204253747526299418925599142160093030402832, 8019622886376544023903736395966793610476428, 4317829443661646527749102151690275549040704, 2058596380034087252220935183212646079037131, 867245871780945020324113865950289767788234, 321776891397962042971887513582215517317589, 104669005360375790826302655862368672629034, 29666212547459430321483897934761097417800, 7267230858260232772331934602407776108672, 1522350625201779115149131050818314522976, 268883882213333265178675250809968995328, 39283592232292309138067664783110535168, 4621842955176432326603525528394808320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 3, 1, 0 => [141420500230510677159392435156226096000, 2472981490756540690858048246625688192000, 21014162970596125438712069557758080862630, 115599551057896205120966360314522551041130, 462680742426708468561275439996822404024715, 1435604429418169156717853293568122772573100, 3592549547215542390994075982807568703582155, 7447559155642070734891183705084539011724990, 13036162776775006779569842677446540747893164, 19539057580017220357697399721092726401114272, 25342280117817040835390906323200801534401931, 28670112885900767356403262476283589681110882, 28461068533089427141336318106655911485677714, 24901267563982298636095572242887763956385688, 19260961108643257076633151440065250955348885, 13196535829866615598244756205408690881838642, 8015914125462625787228744965856789671031268, 4316293072348522569693068484015513412845264, 2058050145433749061340872820703777869850291, 867080294530560761879294682096279624975804, 321734498615107986661901979306632379988179, 104659956280574508358943890409650930734924, 29664631083850199967562011357613871330940, 7267010362901108783993578819973920210632, 1522327031863776560060703254246118313536, 268882062429175782955646258798365295808, 39283502138691432320071576956972192768, 4621840804514344151646128893279288320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 1, 1, 1 => [157133889145011863510436039062473440000, 2715109826724237929114886316256762064000, 22812458884503140724638710566320397308700, 124173240648724000606564251137734252909470, 492163306903610203862598582141619922800170, 1513490206194871769849679828237054105550185, 3756938302378525518551750575081620841325085, 7732169629055611092157040995042020512363970, 13447938330232169977881730348082168656979430, 20043650281122532447011621759945441876817886, 25871164660791096049042446381821291402065988, 29147656013558391105072112746723568272549499, 28834367607284774408357494100073635711070591, 25154707399749065827383737315937461666767719, 19410638594681033204097678970658550246314949, 13273438537827485379413180631091770986880120, 8050239895758403210939880113128304325380164, 4329563706573989201462818573844662859379552, 2062472727842439336553606834008844854105638, 868342013548332365069462360248715760713117, 322039685861576195213930992095062634552925, 104721719888452898613165572081302154671458, 29674899025571356823866421752596919084296, 7268376411867850925077413682155557001504, 1522466910475857637181016026265584329824, 268892414681081149701584961707584113408, 39283995112255659715323936040112007168, 4621852148863478106882555395185720320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 2, 0, 1 => [141420500230510677159392435156226096000, 2473784928537813121231946248005358656000, 21026214537315211894320539578453137822630, 115686611918420854145619443713549258450050, 463084105126062038076912136182830786789595, 1436950902138274594036310942111678616865440, 3595998200036230006374504402376580882869095, 7454605653689693489696183602935258270180690, 13047952071841069421924091807958372584869364, 19555505529793650112353887089203249103539388, 25361667275510655885780287424251539057878407, 28689600897188101300963075808087823308456346, 28477885189989048083284133746551980355032594, 24913779771518904431779210570664252528719260, 19269008115273729208499203615234594267952565, 13201012798270155206391831062594439978388926, 8018066961854694817112064879319717942293084, 4317185567493218842378528376064252265355412, 2058367720464488833303349541381026445569455, 867176645450265676692601230608789073125684, 321759191175544424195574767066124193647747, 104665232570367756106507605357655293646676, 29665554216744602777193781116615170468328, 7267139222104402843645425443319227479104, 1522340837151887508754162574022038461152, 268883128641473880669495460840718717568, 39283554996732636135217059126186221568, 4621842068102565738810986889731128320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 2, 1, 0 => [141420500230510677159392435156226096000, 2473321406740925180631620477978625696000, 21019261710361892785315653028052143422630, 115636389684263219364175194687060495504750, 462851468471696410846023306389122059955395, 1436174578926365727049189800767578014137490, 3594010689462861189949757425882766300726445, 7450546835217412552557475227137580149015580, 13041165808880286190272241578792605704013544, 19546044898463262137096608985745545187837328, 25350525985328276134637609556778952505576407, 28678413018404351464387551256395646103607396, 28468241950596752883857252097958904544792224, 24906614005170100023782352947702860376327640, 19264406089883673674480166746280057226951275, 13198456430484921414821418600076820678430396, 8016839771471961219506269660299886509485964, 4316677754620666800865256021887442738948232, 2058187387568113141985493105481413222877075, 867122051086740471726822241212210601459574, 321745232219312923330742761036074037150377, 104662257199216780450061421537250926063806, 29665035018963566924970170029846321346808, 7267066950030986212768370735412160312224, 1522333117143260418165384976429401135072, 268882534260554984471808687416933334528, 39283525626046708938676278603192096768, 4621841368380812678014990929861688320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 3, 0, 0 => [125707111316009490808348831249978752000, 2228056573280952877645911364499992128000, 19173905647997358208312602344806887472560, 106723306020366676591375831957085687180280, 431802224439993796055569189257749470380720, 1353088771003340801906227169929111287449820, 3416405834018678861228555163968453801428800, 7139193639795560970420450409352456924722800, 12585166812460730479612948550446738132145208, 18980583738429681471043967178558900208395480, 24750988512233215989438001357957736231277456, 28131049769802302294973636827514604693384308, 28035806121179814607230051945485648897686632, 24610050704134219116264121464995351286717996, 19087583911738806269653983097906113662015856, 13106790944235036408283284295157095052936232, 7975582192433398459622029283021346606707304, 4300603831665074725235292505042475340637152, 2052792575922925316241199349247687035096832, 865573033073750577961444611736557392314476, 321368371087209843360361979252097497566824, 104585590705326853605368645867740826961024, 29652230438299121962462882794515485560720, 7265356431491385592465237980566740340304, 1522157329708625072148200005880947885920, 268869482407548776955382842595541234688, 39282902288182647441943125542815776768, 4621826985529202994417740389932088320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 2, 0, 0 => [125707111316009490808348831249978752000, 2227994770374701152232534595163094400000, 19172991290476975647255294821722965616560, 106716802120686023308475222620362399013440, 431772607280807759557652557217739301818360, 1352991784578129495830488991140027106681640, 3416162647255470716170738364729872058700000, 7138708258013289248995710868922892817356120, 12584375447084219042686183929203449991932968, 18979510644204906627507894152388632466468848, 24749762738010782124953401194070330146053304, 28129859583823375342305800419720057392603880, 28034817725107034925609079239776389559827432, 24609345960712423407105234238484781586492432, 19087151684658520445472090383329977198303816, 13106562932088353657834136454628642114711784, 7975478929979728869286718111394979167982392, 4300563839928114166221464257948170404349936, 2052779413105827424111634941093835847937304, 865569384188871011258479048527647948597976, 321367529925842138191649098526676173776288, 104585432314704945632618910433238797615720, 29652206695145559717613421270184211197784, 7265353705397941007989433522010255906240, 1522157104499494505483245619825931517728, 268869470486181476688298332307301931648, 39282901984400528543122724227628064768, 4621826985529202994417740389932088320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 0, 3, 1, 1 => [188560666974014236212523246874968128000, 3175912295737102611252078492166222032000, 26079715650318333401062641439156211448840, 139093671850870240705644216073643787044370, 541470820175911312553116166902604039492460, 1639083894466291360562210421799247229828045, 4013350410065850249932966816784983395213845, 8162915175221031032550782593995217928533950, 14054421871930087342888480169792610627872502, 20768920838598886757421779709770082578560530, 26614955215441147996483662409778294730682698, 29806335839167400489297187040807159690906587, 29340470158224747823956365562220002456755985, 25493105814095377437833504586287150463262083, 19607807001287571585942583129296810659546937, 13373533082725374868657043831337530638716660, 8094442259202959366765859637476446220540432, 4346489704423662146217730185826310829678156, 2068064831751285408388332050516616967426056, 869924803140957551727868036069400657247153, 322419740293859857973314536608048836245165, 104798108795102968011303282825050424617058, 29687515830703272962892416866230746523336, 7270044469682077647687004743711604715040, 1522636678343034720335236119791807838816, 268904904574261713951258020395174042368, 39284586424989439639609832931408979968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 2, 1, 1 => [188560666974014236212523246874968128000, 3175788689924599160425324953492426576000, 26077931291041855033683811928683994232840, 139081290179747320780326951363817914990690, 541415828956079917792056611769869531473020, 1638908301447141214354937152198833545087925, 4012921194408114048349629626445814264354965, 8162080267839836374647274681404702918335670, 14053095654520727117397410703855452255033742, 20767169363654031304717432563984416056588906, 26613007472278813134869629075960845527143858, 29804495493268449722002731984757599105184331, 29338983640449019130786439125582373590517801, 25492075427438037870158715986372596760903259, 19607192993707991583479796807423940618139241, 13373218551295408677646757519728853722282860, 8094304018378140752106635852329381373080248, 4346437777858488526635669067367779672205268, 2068048265372108088351680572731192608602288, 869920354467049699429611296905891825682881, 322418747466877843684431841540746707208965, 104797927919038773914946193964352294502530, 29687489613673001420555816998338393400392, 7270041560848446419528165868085715839776, 1522636446261216704695101758782659578976, 268904892716378912335788872200690023168, 39284586133499254713867004662004819968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 3, 0, 1 => [172847278059513049861479642968720784000, 2946700767176015984390985213946773312000, 24468552507411342604889598230463304858770, 131827317135363223384462116122559382465590, 517852943521951998392556594391580543346645, 1580175343372228279862272978217563903904280, 3896129469931613304777471616186319571578055, 7971927809925952340003129068689626107388520, 13794961836198785323980064879108599867960096, 20471167249599816754928859489196596951180684, 26323594029008238741808563394220519630827029, 29561617857949744494526842277903875524528982, 29163265906148338890086228118654490608399888, 25382198999076106622537375608803391077180498, 19547760936584631062724865925239308478943793, 13345432905560397339670015102976547720425724, 8083103800401044901089703593192271725786844, 4342562058757965618679874249307633505816752, 2066904438601631956121375948270351859906441, 869635105601295789953800527696567227594640, 322359408570685397474700666469573315568223, 104787815032521334386390440593422374853690, 29686113596704821023982555037971628079544, 7269897746629834710201461778893117107104, 1522625600631463286435850715775788615776, 268904367131656659359307227584717517568, 39284573836883553152055202349186131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 3, 1, 0 => [172847278059513049861479642968720784000, 2945773723582240103190333673893307392000, 24455463159329729600460741242801641498770, 131738356696556176242596706870760101534990, 517465430395019773626521064628844409987045, 1578960119741262222934765348022247979753980, 3893208347109692269708570943326072127900355, 7966332830834065159551557811364033581913980, 13786199603687764450567825751779710797860176, 20459743913931545488338642721372413349742844, 26311037924075762165997301726554618762176589, 29549877028186274759222387758858686005667522, 29153869027788200441502049621411740033549348, 25375737083956400010852709790458839899406978, 19543936129982523489371474794334265439788573, 13343484435261598728441020280114943571171304, 8082251153101125448671733411003545471306324, 4342242814186617167093462977199055142515312, 2066802802987691648732159438782367344692681, 869607840875662058019103280011476171728940, 322353323763214257483818303496894817903443, 104786705375605583845792057946358794266230, 29685952444196489953462489641151919671704, 7269879815446861130880084845594918516544, 1522624164691331088575076050797648661856, 268904293433995218132814195117165671168, 39284572015736327305783871976701011968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 2, 0, 1 => [172847278059513049861479642968720784000, 2946175442472876318377282674583142624000, 24461128339805690239129098998365908634770, 131776813743737359024971038987416925595450, 517632754929500484494971137695847548742525, 1579484246014398542417262494417770026257670, 3894466837956370585296841624386084678045345, 7968740712781244442327958165198912851656970, 13789966695395046937329738471752390003171496, 20464650278510845951340291221882469486894012, 26316425840259648981701152001701994130463009, 29554910762235169654087184520750695988742584, 29157894625648124248022696472032552329983166, 25378503365247077422547252032314815206965486, 19545572453655132214240050436888685281385355, 13344317575040666867470302613970871836006274, 8082615572037440768243602299529628128917552, 4342379212482093356130229183657854376608288, 2066846217518559280391431277468434064561297, 869619486087502287904756590610083530337394, 322355922767080306212684948248490329480973, 104787179424284712900787441172877292493776, 29686021310916254845195000000297100545872, 7269887481771135250102950613075367367792, 1522624779008029444327520803044370063776, 268904324988656977408544196134660890368, 39284572796265872080972133113945171968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 3, 0, 0 => [157133889145011863510436039062473440000, 2712622259747605981226471350446628512000, 22787681792165092122606446225089395980700, 124080781721471749491615515548840098827160, 492117094104748681900216796223211221650730, 1514548785310327054466540003412435876350490, 3762594553476574452646397954852820630203430, 7749414425318145786429599133603215719813530, 13485756894978225315226086407444665716657240, 20108165536474853065905156316405320329089728, 25960183111449256220843152646548685234880630, 29249318158811030008899996510068114264326422, 28931884911306359867751376431700950138942936, 25234032873137844086831528865736824532459848, 19465691918135238721264378585700021070359454, 13306145940628423879094771172628219559156358, 8066891346172800038149285079829355602004896, 4336820121447095413030086165841005305141928, 2065170635722590606165864536835141807865566, 869192923759650573028292710422071117686482, 322265391305382250153967266697913264801606, 104771449425061046713876383724205203864182, 29683841086679156112665099520757279962252, 7269655600211891957153974406314389942048, 1522607004526382452581002343297456725376, 268903450657636348612716549726051725568, 39284552064296213245910570103630931968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 1, 3, 1, 1 => [219987444803016608914610454687462816000, 3607543792999152898275435541059954384000, 28946671999124354460833888429736603508980, 151356520488958050385216063067548148498790, 579411976295647143496331140630063488849270, 1729499472043279766070270374364258048924465, 4185874986588280788736876726987227992397945, 8433429728394837572340894154303355178216390, 14409332996059322319496491997948289026942074, 21163602419306116648972910484564449756354010, 26990435226944257993218588421204863705364716, 30113910965042016551197365542459880091600839, 29558336079129272978631312707640514889452827, 25626867786712227758734273199589344678887431, 19679038686143855818510926462479654322434817, 13406402248171405237946146878559356740438532, 8107549751805427389436567659719383245283056, 4350986405125330972756642169130734731060140, 2069383043035866839433075263559826711429422, 870251898137199460807352719705118200035993, 322487545174974070989729758908129199009109, 104809638420571331145296486693876645077650, 29689082678128353142994495458820737451208, 7270208153445650592450705001323989723040, 1522649023246095912658164647496622310496, 268905503013457748624634183917342669568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 2, 1, 1 => [219987444803016608914610454687462816000, 3607481990092901172862058771723056656000, 28945827369515045294799054476287396276980, 151350973860396375730776372105548368579950, 579388674071342981776404787150304563794990, 1729429136029631480909061916339350098963685, 4185712605678003326577131901939379392435345, 8433131737012039809131362508749254133822530, 14408887052668111756211828014829640218041014, 21163048537650672062475075864950428276610918, 26989857171438926622172554676589734508667968, 30113399713962568640056324855048496325917359, 29557950753668417757302004678831280943415135, 25626619526669212039652966721689121548471571, 19678901823260761304606124921358486129893969, 13406337760924483634447709704802411241212000, 8107523867107298443887622838467334845417956, 4350977604458537003079260296061968627496016, 2069380530293497014429170897206576370042162, 870251303079612097300131132913964328493937, 322487430335559156107712645961744549328905, 104809620814140970789975918400912108007810, 29689080614561509736626778383176744425256, 7270207979724251358809285370333353820960, 1522649013890138191446673570992615705696, 268905502771256318443393111643770829568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 3, 0, 1 => [204274055888515422563566850781215472000, 3390105718079019962662616821519522848000, 27495891370470938422965221122870214294910, 145143947539008917118289151685680743275030, 560239819879123068741745823963316889050615, 1684114986871824601535836762286402642586330, 4100233062003062157017772938335104109840965, 8301267387188637494075713910793287918891580, 14239560800262670919423536988306656359795168, 20979779314847621511572527204875159927044160, 26821182695590754965123145148646467131535147, 29980598016166473212794480188132766926659388, 29468175635220709867663807852874370361308036, 25574422545950004929286929622552675150720672, 19652803894981390408107053105107213348807227, 13395139060716544904812724864961334064284236, 8103416196154503244654586247895745686227804, 4349697750083952801386687873559565255051368, 2069044863628560344278162065242230081217199, 870178142529789877527827436266387784927078, 322474415123455066236255789304114459822857, 104807779121673655328122705723167153437214, 29688881197058112999370600589639520467592, 7270192459845980441729783692279179899520, 1522648240876503219388307659556807769696, 268905484261654987239083643369414605568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 3, 1, 0 => [204274055888515422563566850781215472000, 3389642196282132022062291051492789888000, 27489754849342644527541250685609545334910, 145104861863650078836651958156354731713730, 560080380078423802193203706951334226141215, 1683647237137260212941567525505552009986380, 4099182578612407529232626805563598595404915, 8299390558996484599258238465878790742807630, 14236824326789269529562114053511389882520768, 20976465500343183034509990927128554240660620, 26817808408002411543743873049812200865249847, 29977684290883811176011404794563369410111478, 29466030040195339651493463947277319216827846, 25573070962744345751976237451328296049179332, 19652074847780236457725404797361557012407617, 13394802700983696796455255689588666210611986, 8103283893966007395619542265929686239244064, 4349653636462689377216063048343206635670388, 2069032501829723181855241410728893398225519, 870175267023345321064124012798126575613208, 322473869601290496835115657174243491524507, 104807696840516173480492747989903410202384, 29688871702125883276834979679941157355752, 7270191672255142242819972748211960917680, 1522648199051988873760904388658052678496, 268905483193273866795059930217629645568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 3, 3, 0, 0 => [188560666974014236212523246874968128000, 3168264186088451591346703286725128192000, 25984798743056967592421583388204298472840, 138533823355615375140542555922209367148920, 539389170969783013073652781663088742288060, 1633634172328808841953792124767556983685120, 4002748328409746216401572415031181421839600, 8147220141100987241857964665098143474446620, 14036801887065172506248706444141331752749952, 20754687112371919024244380879265024831993400, 26608548573248787207173066511062189655279708, 29808644712153168971478199280429235676599072, 29348691074243173276282396555870477416313020, 25502957722408687583481940335926136177565428, 19616016027980317811691655822224653920148712, 13378872405826165702304951672081100274707180, 8097262153702779897493961232372034863697032, 4347718113682951226113501183024125551556096, 2068508270836757964256978056617665171800516, 870057136933556197601565159107930449086288, 322452116242190730081891531503460345957600, 104804506480164307319319258051662849003028, 29688513170700643377116367684741684831936, 7270162670128019278435116381193038102480, 1522646695250276198811068874804853843296, 268905445644031262921509435194791885568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 2, 3, 1, 1 => [251414222632018981616697662499957504000, 4010251530135395691838464540285550032000, 31444200255582026430391907920149465777120, 161334945490557619414747703404423254960090, 608249666005344420495856428756192794567640, 1793664185612938043045664543548670284229045, 4300097812967640374293310980098705612026625, 8600309602616877144095139003849663576797250, 14612997541583747762000734935542685696320586, 21373831676939834082534415825497747829204974, 27175588600844261254782870184661196102310530, 30253869345376120308933920586151832772294231, 29649467409690845727577421751326918683405773, 25678065153982571577574407400219012079713539, 19703849775550439580297663686502774306929733, 13416752903980281103152755636226444787980288, 8111251940412680692049480267677759590622620, 4352114567221634309958020326338974804482392, 2069673271614125787249992851954966075099488, 870314127475775942820664430226696588782205, 322498467583614237785024969630329668736581, 104811167742497715547083117454922273970162, 29689247014786453735104238224118041731784, 7270220883764095699573791486891790764960, 1522649656286256522341338366577464243296, 268905518193703253996958474837364685568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | 3, 3, 0, 1 => [235700833717517795265654058593710160000, 3804586908856216447473920379424135680000, 30144151446627015941017072040177644723050, 156054033103260765265337627830289923381350, 592777076519689119709011687914824467011625, 1758874347306625416549311400548502919963500, 4237738815831687287438814829517776673015475, 8508938227353308353963270547853939855220380, 14501651288943272180677330616430534426115260, 21259620074339418287324593551265378912983600, 27076163803980584423587724635832092204888125, 30180019311434580198930845311201015245399630, 29602525719366982161626280711352988763567588, 25652510351191143943113673385727592297969230, 19691949563965480087700838627210147074428797, 13412028567637616161111039616274928193753328, 8109662203186299227704887516992225837189088, 4351665052553215615527697424178614947685292, 2069567784637744611979452095136960821573745, 870293942893427986738999793617423796412768, 322495397687531660836343294202287620365111, 104810810617478267473031806844022042303786, 29689217159418914120080721138359098835704, 7270219286283939517392475889893596339360, 1522649615180196579198809163365391283296, 268905518193703253996958474837364685568, 39284600430744207296209929865346131968, 4621865678687598234657228199304248320, 420918839090337701454422846361569280, 27851087084800648918972504320000000, 1191429269864766750925737197568000, 24738882490463289982215782400000]
  | _, _, _, _ => []

def num0_3 : UPoly := [1, 7, 21, 35, 35, 21, 7, 1]
def den0_3 : UPoly := [8, 28, 56, 70, 56, 28, 8, 1]

lemma ok_Q3_nn : uAllNonneg Q3 = true := by decide
lemma ok_Q3_pos : uHasPos Q3 = true := by decide
lemma ok_n3_states :
    ((List.range 4).all fun i => (List.range 4).all fun j =>
      (List.range 2).all fun a => (List.range 2).all fun b =>
        if (i == 0 && j == 0 && a == 0 && b == 0) || (i == 3 && j == 3 && a == 1 && b == 1)
        then true else checkStateN 3 P3 i j a b) = true := by decide
lemma ok_n3_gap_nn :
    uAllNonneg (uSub (uMul num0_3 (uScale 4 Q3))
      (uMul (uAdd (uScale 3 (P3 1 0 0 0)) (P3 0 0 1 0)) den0_3)) = true := by decide
lemma ok_n3_gap_pos :
    uHasPos (uSub (uMul num0_3 (uScale 4 Q3))
      (uMul (uAdd (uScale 3 (P3 1 0 0 0)) (P3 0 0 1 0)) den0_3)) = true := by decide

lemma suppressor_n3 (r : ℝ) (hr : 1 < r) (x : Finset (EllVertex 3) → ℝ)
    (hx : IsFixationProb (ellGraph 3) r x) :
    uniformFixProb x < wellMixedFixProb (2 * 3 + 2) r := by
  apply suppressor_of_exact_solution 3 (by omega) r hr Q3 num0_3 den0_3 P3
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ok_Q3_nn
  · exact ok_Q3_pos
  · simp [num0_3, evalU]; ring
  · simp [den0_3, evalU]; ring
  · intro i j a b hi hj ha hb h0 h1
    have hst := ok_n3_states
    rw [List.all_eq_true] at hst
    have hst1 := hst i (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst1
    have hst2 := hst1 j (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst2
    have hst3 := hst2 a (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hst3
    have hst4 := hst3 b (List.mem_range.mpr (by omega))
    have hcond : ((i == 0 && j == 0 && a == 0 && b == 0) || (i == 3 && j == 3 && a == 1 && b == 1)) = false := by
      cases h : ((i == 0 && j == 0 && a == 0 && b == 0) || (i == 3 && j == 3 && a == 1 && b == 1))
      · rfl
      · exfalso
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        · exact h0 ⟨rfl, rfl, rfl, rfl⟩
        · exact h1 ⟨rfl, rfl, rfl, rfl⟩
    rw [hcond] at hst4
    simpa using hst4
  · exact ok_n3_gap_nn
  · exact ok_n3_gap_pos
  · exact hx

/-! ### Section 10: All-orders cubic submartingale barrier for `n ≥ 4` -/

def E_0 : BPoly := [[29066235454911366291284055495303732972122678304068701008752934340258816461787841725802872952614413405548238906602470298449050234549919058944, 93799872273069004891268949730396675987651393486850212394146397507252032675811471005566139490537664769792256069984739832196766292814660242944, 128431097072842007780712890840874619193029662524847281584703547116298097626380446394809579692906111494258391968058792479516383255549937090560, 70466034203692155987364581535550468291424801395155259120358118921262316934850026429523283815938457423505243237474853978041448676533800755200], [153004612703260354291069227760313171034739325274160636962913967514995138990682084273114701833522084079361985721549959995564727670674196678656, 526140727841100944163791966583863148909174322183037081071759681370645892690777825358893107929795191326085614579092701751815923502163962758656, 750287423918121359725045415316066010716439963037024595727845624278322673320323871384649837068536815289885155592550177361000729124181906993152, 420335470022659474325137006461034788897382224483045621041591588177836166050014060660651662352269626071611325039959208248330164324727196794880], [336853256788882676225485424558857552428435226696261963303875375802951269223692533993019206407809377133446931827610764806809613562956226455552, 1248011468573349514012508207000984196287102807622365487376461032887594276045659615033201711960723183730453913802594354081765029294426303640576, 1862954774061071604901257264880066510806573784505598096860771808485178374623754909333559735876280230757960463886562289907515597928952999755776, 1067159254679446763312074127282490542769013946394677719039182785214015034617667595266597502274995663550253898777104912814727021962377332801536], [401022100665715424239052933446946171043835681590180121132425923155268720998886090904890080397242071911439770124811473445207625478245751341056, 1621757887828116051070034630633856944932203799987340962985855598260797265890792709721053035651156943625226791099885504069118541468188616010752, 2548676629814154619818224952077460669128316662058295029937909106609480938659726112146996325831955144605579390465892373905808893008731839209472, 1494953444884511211532919788551803355433652645246846243904671760997585699732460541352362334307301072710402276850173007745593308597746940837888], [278357368404547493331276459042277138990775503336189889721642001707609689390785113321031497885755514038989739333092684953931014610255857675264, 1246944728146120878448312978103937920476213678792459257867387852474729186047704884447594282852268901388506020277082353744008218792800505902592, 2076330973219002865428226871257669262401000230229437207755938950970160571478148313621060677601397847603938901228231564868486414595600918724608, 1249028486275262201120291952493894243977050966229070437921720394146817368953849030841565312457909177698316613835836143039126944907316856774656], [112821343599613367568769129002845954316443331800422576427991751366440789234376411181555636899923087643531771151961038368221419578889029949440, 568296778623644511521412100563869801812249626601051205700825497476337191864303229994326048039247374606204275812262325209609636199724213366272, 1009734674900802206899135612884068874186572385542347387128902696260800292656399819332066335015598268051660482457284489784060629838575010230272, 624121054458551089306073809961962889863367361563471467708168744258137107445251972105083663621655957904218907283732285073880507419785629220864], [24984249226418425683396827939545521526596229085449900696362994649733460866155654185018927071276431120601612058960259281296096930006456975360, 143187677692313754871182340201807587033384440798298144580644045455201809113326399390820484895494800076650645935606604116114508454493941311488, 273628056854833889157428936772696964978684301331190387231647112367000622529395857759380506651657702466088278700861005741174943547564722421760, 174333787149959320026224543889516073214245818943899215556555721598353199546747749637552887616973921018662340871183844051680497233589874917376], [2440573393374108436027834798313861952203577854487954486067083189051880699575421437781842232712277398901619537985407307110855732557832552448, 15957187694539747679864211720509269133463455374309944508704624865383126215603778715262411006612445021040819365123258119293117734001550557184, 33158286334815693817162568331494954728669322634806958158136264678034275214860878739109282823508837637687592529325769829288740666993039310848, 21986643150359626446198895861807156242136710027423600058948527430971634745540357975514010375705573754209094266364217284643279761799610368000], [27520487203293003476357972435212429292279097280834278765418725203293981098864572469757045943785334648624410041699775618853122598350356480, 208835302548102211830434464972785002738883445766092048506073648386172778975173912351983427787404613154664771095737375752696069542931595264, 512113760143512991942584857783151380710354681400997519732272888000513593631154494011280917357173262566585261339157883465653310813217751040, 409050207720961164374295635156862184803408357984301075563600984082687920152529918372684491115010749703506718628964468871347324241511972864]]
def E_1 : BPoly := [[0, 3114239513026217816923291660211114247013144104007360822366385822170587478048697327764593530637258579165882739993121817690969667987491327744, 10049986314971679095493101756828215284391220730733951327944256875777003500979800464882086373986178368192027436069793553449653531372999311744, 13760474686375929405076381161522280627824606699090780169789665762460510459969333542301026395668511945813399139434870622805326777380350402560, 7549932236109873855789062307380407316938371578052349191466941312992391100162502831734637551707691866804133204015162926218726643914335795200], [0, 15651865762724033717632824007602336361576083873658315669272595133232672635180533475032624355820876013463574008262942900074561377099023137536, 53979366955600891851955543620454809934461243869436365512939904700241344811873862130147574332005156602034880743933791008301788582047805697536, 77111634780185400588379537078739862903469851587516735216128777419710641079565811566855095305993584508246409732669692664201190792500358986752, 43238340303354021331076807285734582782591340342694804827916493658817591338653291539418716787336580920338324539039638282269011262431643514880], [0, 31573867693264731328361295064998025484382320895726599112765201373280977429895832461637409228971492352097762791627596347012554860407449528064, 118310906785659507559955676426040789386837551773296481521427068118654113255784407334663246964619449004110607429069656001145915277852261509888, 177747660448054562758358275923412611338843358165310851473835609425078194367576970282887069289591930140627342841480827570600431677695900906496, 102126205535844402392027353221471522299697779171028808635432783084197767555346934121436479170140459449051949482470174292791628619157824935936], [0, 32528546373051580703181368985525650705257446077324457319383888932911623957611544456220681109110144448585296097180576924754140528394643228928, 135284634568539771678242794972586997427599658946980635832627909068147371486090031160300782108608046570859686061715300298255959001571666607104, 215827348910335111009923827923666262330236419268690437462499546441083768036705653437804119548680145661751228078430528057637536580120790463488, 127433245176446522903593693445316854702458928296816612523751431057251214421940508541056159283511441494590123421629171182019720507174984296448], [0, 17954378013214247312724291232554252227365159808406730208481977240117744969809229575812367813637307013978966627019179371472874454566681566720, 85084546648733027315110844829884322291202514795958926591683030770372373722349057279255308105313187338672475701792906013103642204870230960000, 145833339988928899535257127809533326420156112873362102538860838754981020199181039773628320262736315352394383736915275520108439266188604218368, 88779184358095500123642673162550363927228791709935871434709311805877756797873426292310378550220751678205797379892647835936439603239779487744], [0, 5051576066670639393594375184887461058008779997819280067399787122785512974031388364054207882035267831932678630161454706411271168658651426816, 28014108671947410701454511501109248131682085742825275186283142976470926150818936032903900184118169333474750024242275759150220811819208419840, 52307977696435168810722123331598468299752371529207552903592651585233499518947732408426061111182356731334447093057827036398415532282052591616, 32973609782048417875057590199434998480746295057873286118005542606680002439059755220105608426811015955408075633328506560165372543974081019904], [0, 596383104741880607268779713360859273404754914981571482134061434661323184344423073210582035206176682401092679475501938968287371840282959872, 3884879272360885814050835697640924781996422120694440102923119392152695164413357722639611037759408948682872455732945841946931398728921841664, 8033514703632166958319349653982162991812153318001240779667929725508312006899642437771680247198622778138605501661863515589358511341650952192, 5292135683729426029362576147873357968132473327863749476955331365701564726308824534692160348368888063700520207276572086725146278329146605568], [0, 6880121800823250869089493108803107323069774320208569691354681300823495274716143117439261485946333662156102510424943904713280649587589120, 52208825637025552957608616243196250684720861441523012126518412096543194743793478087995856946851153288666192773934343938174017385732898816, 128028440035878247985646214445787845177588670350249379933068222000128398407788623502820229339293315641646315334789470866413327703304437760, 102262551930240291093573908789215546200852089496075268890900246020671980038132479593171122778752687425876679657241117217836831060377993216]]
def E_2 : BPoly := [[0, 0, 14725237773158425781984851242364209523944198304546764923402458160907666939196500076256482936809239767315350835729545798338318278640087789568, 33902088484396070824096150185423982023870986377816542943051227373463346759422326240347120437892510556202023586497026297808872506561261383680, 30199728944439495423156249229521629267753486312209396765867765251969564400650011326938550206830767467216532816060651704874906575657343180800], [0, 0, 93351230861324814206158900004407999329756061884944095638974585239535634554787772362465071142314519110464439270644980916886470770746522609664, 226113231386856732718304237977050062529335197578291533771938997247931785633560358009705262690417344806994999058434514037040389193859270397952, 203153090157855580747463478372459960398118847682988616077533739887239929755263177484613417356177091148569830972219204833950951625383917240320], [0, 0, 248841746240686969199909812443189641987583553083390800282967015766605596302542644410703744470347425707931202577519690057742134212830997078016, 641055381683572904467689759226647627856269873754199604848853896928418621402929402496264122051920341909169699791473915084244862430711814742016, 581458183356793694892416642028824420329156478054894453853397106972061435576000902643420783829908161477561096086039250300242559526357873803264], [0, 0, 360919506248711382209245434494179677360988125815757052263375655139951376732553611740043777457176366300290055277037517594205286418128762286080, 1001655741479936185423832022135348086229004109809768788487068901440355502158838674292580683215237089325352289517854087747352373627050329972736, 918237802849163701182484186667153508008626829871381684636736856565795927909149770649970553814607603774568291616397381899245396505331236929536], [0, 0, 306956898728333804598544536095105367683775827663427015241768969503100480090863676578401699275085769144396950315402084746525785451929158635520, 932068268523570904950905436366282666392845780541739624873674095760613540331041303524462489495653632770256147699996236113488095997316893765632, 864849718138168092108945466431468874518750880027009935833842971452515884879255739333466151334928772691183683206087276071824640441659055136768], [0, 0, 152787692390464126875510217720533293676306053245529032339086815572082218266203448711329466415837185836715572369907196814812308510765578119168, 517377149552574175927832789831593165216782821070785434394089136443606489147404260217080117226023998913384045249547850046209134915356743733248, 487011176560575671994801053447941449631900347071236630210859417650231036947732726049663947908127070534455492052884617584407248588855442030592], [0, 0, 41259744117584013562831660191289937976830902719250114519095406122907248393865955380044782871495407862620930608006223942346038193298965929984, 159567908622966789310736376577029758186918302311871372883387970994007715041353048460401560315489910107830967660306343106749371459324306817024, 153062981863111375617680665389233425795515073542948142379843495889526268661474319019191075100719616076434383362420314587562075289212910501888], [0, 0, 4780238333669475859309023697698611663668799018946183283327631052358350135121672776507908630297341904091616239151248770285916682255047131136, 21755113551422607893214109451597440773091465029190235877820628320568616228497677736934167841077630185442336814461744420719284306340394369024, 21577592942638665281824600226650294057333301669439298983384926446888946825387828057141325884590563004505587547735252815771932437558098395136], [0, 0, 55040974406586006952715944870424858584558194561668557530837450406587962197729144939514091887570669297248820083399551237706245196700712960, 307588656283032409755437040204720288308650502408846981950472395959169633554889534824938671799667887714831902024675649029979648692461764608, 409050207720961164374295635156862184803408357984301075563600984082687920152529918372684491115010749703506718628964468871347324241511972864]]
def E_3 : BPoly := [[0, 0, -717429107326804792506518458755475567778349965525633738676374310764300796952565333413297435282602255601302823706294909911821622177134743040, 1321238141319227924763085903791571280464215026159161108506714729773668442528437995553561571548846076690723310702653512088277162685008764160], [0, 0, -725708836646892312475295831502159653354137214397659211580447008232370307600887539979014120978274484271513517967639976154484918998595940352, 10846952967244666713648237668433203331397318938019698012061666049403965003936682495072142689795618153990096284020868548768381189522315737344], [0, 0, 7647636668428617611411126291421552296076970224347662467435248123077707371399127403915528600355621508909526452931513888824134779549905812480, 35591745244253517201303097790286614834175387566174705767073562151312284562916112309278355324332267933247251089068375302802388819920360834560], [0, 0, 24618431137255610925534365805826113097645685968068818766244982628129045708312618967021452186782111572066371449449694928224588948061186095104, 61934025340436786262222566278722455438005501282451671520633353224196294968741971291448700148105434659258697605341531506989142449359598944768], [0, 0, 32606960131838235577986608721704987449618685682883064152074319356443877851130669985050529081869713127109861943872013036290492954272658633216, 62563749994799795041078535235598712864751865841204327322018296203449737263334939941315923762807941337468972901971340188849246484280560519424], [0, 0, 22420041795709347841095623069258820815364491972279901333991097491371317886066443576419004325184047601796277340936264849743739250508202133504, 37095633520215090377194926178068468869550080498018301077428608736268348268050933459818253920711522327261072794455749211603517319012909307136], [0, 0, 7936255377791270767745284948092347461040585667381470980197574299096178918607780426448462994189756116885173246556775259658949935241186422784, 12159819687611224581039348784471735393908922744682215215513123564205851159695257527886163283697537637299359953692833215234909670934326821888], [0, 0, 1174419218014899212219987445098243593947990431775920111757843719187117047956269764774659373116496475036435752256537360857339328614999015424, 1809317916954686494080838876540474377132373988052116269710268012659431615035018338931384805780149481476524137081522088252422969500198035456], [0, 0, 13760243601646501738178986217606214646139548640417139382709362601646990549432286234878522971892667324312205020849887809426561299175178240, 49376676867465098962501287615967642784883528321377466722199373786498427289857811236477622006131637280083565464469136638641789574765084672]]
def E_4 : BPoly := [[0, 0, -3944069482951237500506072254226082132812207852420579459990695208513260139996039404073957033523213595841783774970191483776425004514645410944, -8885239921517219221544726051227562529937118930296335720183370324066921460990980187336404160637441074788785034002808206275685296562944164864, -7549932236109873855789062307380407316938371578052349191466941312992391100162502831734637551707691866804133204015162926218726643914335795200], [0, 0, -20998333605357312998703924243195480116037904635245359935904845700236287708842021716040502806344233261192495001378746712550870339551189886592, -49931448919124046018480209245572806331724910421599013944298193115505734152297120581080988862561538673886533055546763891725227019798055356032, -43238340303354021331076807285734582782591340342694804827916493658817591338653291539418716787336580920338324539039638282269011262431643514880], [0, 0, -45228908941240620569773264874594329082399021476471799701125285589254376523098443815741696448735611101017777004165027137667589383717291417728, -115637290488411404108826767426910894604268509007907945872764062790330380631669822659302456230006237189313399151849561451246788532023252484480, -102126205535844402392027353221471522299697779171028808635432783084197767555346934121436479170140459449051949482470174292791628619157824935936], [0, 0, -50274871100058525328713020553288059046954863259358842843384262140827838503518273376240775956369720404441001734297721642477808934669519263616, -141313158306730388012787746011565436998429022807575327846147098868185228013458459544168653604667301974118719056365521092121812672744777418112, -127433245176446522903593693445316854702458928296816612523751431057251214421940508541056159283511441494590123421629171182019720507174984296448], [0, 0, -30287213705638066548685810017079378029312529034031054921971811124222878350993215619802700260261515948838848772158446858099645390796202164480, -96228519522275669349472694420596748809945497262425623687575914255616712266851668061161284317968170375438025278930879304259192487804323875968, -88779184358095500123642673162550363927228791709935871434709311805877756797873426292310378550220751678205797379892647835936439603239779487744], [0, 0, -9351958990585545901580609168268593678686417682809874338094630295479516570140946504325965138746323024838340206032102567149846403084110419968, -34797818175559634435195389853693288634753286233142203672863657533861913432856248729346148060926253637002242897952639828425572678027829085696, -32973609782048417875057590199434998480746295057873286118005542606680002439059755220105608426811015955408075633328506560165372543974081019904], [0, 0, -1178731809773106111770585805069949811801566763131060173678655577154774758962975043223768681911828712097739595435755330444292459575855755264, -5368272633280533889058016472147506092833256887288851928273220246528653647488080330501880487493162617395993520587844762748440966353256775680, -5292135683729426029362576147873357968132473327863749476955331365701564726308824534692160348368888063700520207276572086725146278329146605568], [0, 0, -13760243601646501738178986217606214646139548640417139382709362601646990549432286234878522971892667324312205020849887809426561299175178240, -76897164070758102438859260051180072077162625602211745487618098989792408388722383706234667949916971928707975506168912257494912173115441152, -102262551930240291093573908789215546200852089496075268890900246020671980038132479593171122778752687425876679657241117217836831060377993216]]
def E_5 : BPoly := [[0, 0, -2577869796128538142085071000423389030760002723624399239138748020884309475066383738513156669826129688390813281001773850323553551926308050688, -2269017089192130764677754416396821270899470269819881494874583090529593602524327914995768694523396201186689833350067608153206665187133633920], [0, 0, -15463740230512361597211345210037694662516726131140301748107075345818368069171576813388539131962005703874689188391108212424846566027191894272, -13638777020528048881493965791737038892427787212400192556351660940876907574066519330519956374345674778098243435658166295956412835474710294528], [0, 0, -36765799712564659421446436446349242148043403008610515726286971079318394957352458725108386795104792818190320042693337725091891155263341916416, -33617735502651311099787552202306819237950038371101445446617488080998374995724818067491214002975255253899353195466748311414461927916805458176], [0, 0, -44616797304616946968573155232759911736194891521117543985765835388717413879263507094393426606952253722748732818229158874946818054501938549504, -43579292063923765059998765465682536647662845753754733404045527850519998507961911791253472071141160040546909631234925951541207832586366251520], [0, 0, -29241002619193682469906109598130934067845306442140386489511707091529498615036785322658691932589990750534001773269582846128600601485433373696, -31422325500235796035204415070420720205899444644920258898663605708652669244851401228923604692219785619211400332106402242359569118846006189440], [0, 0, -9859383416539836838360074719651502975009765514828910617117397986762940081874306960647587194023015995099549912537800210045731130122678638592, -12036282708791921579319530308512796413693710603461453784983861620789618686044009871273918649371147706793110129056059463847227076997027535360], [0, 0, -1371302441317519622734833601466084710826500466125274891999376785935107138494767416090009145550236943152867728051031078317681430159096782848, -1983622158138337730302630092603967068860709817335822131059461124263638917486193461484198876181577708925523589897398968374298844755800547328], [0, 0, -16053617535254252027875483920540583753829473413819995946494256368588155641004333940691610133874778545030905857658202444330988182371041280, -38348456973840109160090215795955829825319533561028225834087592257751992514299679847439171042032257784703754871465418956688811647641747456]]
def E_6 : BPoly := [[0, 0, -2093969992358622641699393220965205477999004943483084368275242007868181212019944757414006680029945034716036567597469552498295703446412146688, -1188317161408444464720664730240672708784923498394181033183263414085521742049712692834457810525154959286382173140748940998392396659143494528], [0, 0, -12357625985372892244647253263680512175059118152974470258241290258168459319824274512414104678193624823730502929584528519261294278511076696320, -7268094641440737368681715321626290330137295622672701909208355338593472783202323155104433159605675587272634960461013578615169189905757360384], [0, 0, -28920546862765049478678513945823503120990504750914905430598163654997273741089054525635968655828327893051392997878773924365899308960027219712, -18528296301118412255152540097163841067908779067552185006754011435068678812882334011106036093273775129740878391411633833173613701825764382720], [0, 0, -34503306733219399433085041283631746771276366145101066621286276528131769235748299569847084166199673644982187757687381735656128967867097976576, -25119007090338793072336932467209579637751269475397637944111887327110590493918909321793334114194850045420185383415247637339633049892573979904], [0, 0, -22164815861085522999614156986795933014030626931179218621373044586908246104112005557185452580926036849306279571856785139086020417671694689536, -19068998095569172474876132558495809061950450794068126203368920607076768300749798177169543001816019013102371979189151863457482095658651327616], [0, 0, -7289055870528358993095821401893982036431062950608028302543839434611775963791486728316109411587820981618866124012737060525076130121273041920, -7709155523825154771040433354528131970855485331527674071698753826147414902568397934766101879959828400119288780232832179809487487133806909952], [0, 0, -982122742579494302284534284136271215284860246973371044643880439973009287600916208870935775006720229361441178135660272666806080837292974080, -1336211335491216090083137234660982986650110091957540498935526097125677319017318650452125028840093102538945750281869037439260740553673543680], [0, 0, -11466869668038751448482488514671845538449623867014282818924468834705825457860238529065435809910556103593504184041573174522134415979315200, -25565637982560072773393477197303886550213022374018817222725061505167995009533119898292780694688171856469169914310279304459207765094498304]]
def E_7 : BPoly := [[0, 0, 126647322852168852300958167415378710739908820149886033189686314514650836557655341127802562053553930332924349245665182635823844431740848896, -721544133602923531960377974444397309889851181180372255804761336471323071536576302852571054388042798146566744408465511095762595289982313984], [0, 0, 720094856893958568555504442229825956201358492783655573764720501420142748331149943202697375508599038267292827431566440999347193938483474688, -3702726813234917555499771493921010242654806636708102303775649601701290027315549748617799287874766132445956501862164259508680218786414017024], [0, 0, 1553419484748739218176239988337965924565584920369074047593666935301072476617041544002404719691930268277633697912898881966758453737320685824, -3981155800448053659737104206593505691193013438190981650580414589393025637638950387454801038050969575307576754594077700400784524496452611584], [0, 0, 1606162541404154766205274985788729143887692005904149032089540942528869305440778384069055526559735878558387621605949826262430641898469698304, 5049001597359451406397321647410300937360692381621588663948455737417459891971543104467199867804886739289788638655146789342077358182474542592], [0, 0, 799209441877081890599056938405970785184519121086268050508531512261837991566755203302673585810307453688423712971142857442855476180206993408, 12844248769014440063492792819219946413097830399317690318034235403113844232636511222615133018818366498318309226286208495267858070422753948672], [0, 0, 153018851179876626315475666140760320400962362917423525437623318128549250969523761161127965487456735473301311092190654783659938512315355136, 8815654111268444316052041452745786835334427272147439649342581850528082877155915035857186645088676531751874196341655905362453597915470136320], [0, 0, 0, 2034795362982601756624528928025186350083318511797063221257785133441122149345956387272980548664351194596087241101935004911821894086231750656], [0, 0, 0, 14415302553086461470247959972152232057971274682473623391456624446364930995032527874154250024908180864546635250961853487282107411020111872]]
def E_8 : BPoly := [[0, 0, 505736893302433863193031600698257445778051832663501446632733101011327601715106266147442915429956794345429585774682608191892470466799062656, 327884058382779066961068673778233348789946477623574718916946370904670302570981338861459741365857613040430355896497375873125491855864941312], [0, 0, 2259500280829583119794344250254942313776974858149298847027475475434042253128088499058710817160676318537752668238475236634074111145493818496, 1576185745684762914199776356871522615190700939587649397543902829004738904653830274821031304149090397784922823800529348263333150863846987008], [0, 0, 3910699438261235622557891927788944112785892072352700462387251028104767403114794094219591078882788769784184436221619423543566938231525371776, 3016466051803450279048113270076317841482204918763448497662239491205682733854413579440641989849316820429124950054234355586887358475306514688], [0, 0, 3275580271630385616637704126651947344725639614509733553742507029721977125977803833163600116987472490663289770596223656043486618660601090944, 2872157773615588519245534945914452331356271782301143485096422203250628404827857374143744328804625112881342163053106408136607712706054799104], [0, 0, 1330385587475134310317435902955611950280471965417781374762809153855256566003173590908642140086234321716017839840284222338647888397402407424, 1366631492141622541533840509494200826716553434138170177102686659756104712605271694916962393002045333376966284141717833026373296103526920192], [0, 0, 213748068770741841139795490025991423311030081951678382506122559861405711182307160795951651517565423962718286234094636702087940812428312576, 269029492523140472291059519862103042079285364229905215347228754987382438301362244228861686437176299144373895717391377912560084806070214656], [0, 0, 2006702191906781503484435490067572969228684176727499493311782046073519455125541742586451266734347318128863232207275305541373522796380160, 6391409495640018193348369299325971637553255593504704305681265376291998752383279974573195173672042964117292478577569826114801941273624576]]
def E_9 : BPoly := [[0, 0, 6707181484586455955840353572548581957497751538971310362599057499010523875843153140604185126594939781572848681567183326897882230273863936, -570658916031284476604101854438794615471379935656524469677162000327246035148732851567109907014422232297849819503396656633538281479153859200], [0, 0, 6883925162835938355600378445452616663819361020407994202347777099962826090269054469395276076787426108562361824416402679636393532417728384, -3006258035565954626043084665481871454001478131076226778843441379275583373901213144140593825362769738138439688940428381177467941339376840704], [0, 0, -12275472951165420847416117311451219368383022417618565304354564850775278396647952543847178715287267805828495334423396141968380068272294400, -6637192458893567590821019383215311118551541569865596153621776280210967625667062166320715069931317943133649855299405688170360069380718061824], [0, 0, -18373995452492832938271955669065960898233121740575871765356231005396939560730455933463445154557054811052681415827267015254411812702318208, -7385203756822905555406463448385870747808761354822805063049751102613045850834220700234712177282088039510564983831870028242419485443306863616], [0, 0, -5921778823077929691095813484710706823528489841520622621252946553669358949656602060825175489077300678234672938554651520547520442286159360, -4038686758015296510677551015169604765893125939226883147364808441482068498004490149230861010176326403981493501879968563717949282507759865984], [0, 0, 0, -863195399494080447828977017266252185387023052005748643913233801554429287560898251740136083504345165060791945780187829303970368386510340096], [0, 0, 0, -8119058942792051175852878310283887281215093155776715142679561422776353476046928996756099027136363296803441869715330202010161801562257408]]
def E_10 : BPoly := [[0, 0, 12660061918256866554431626067252290420980594758239149934986866965017418767770897911005800757221130520387016594367532343053709437756937856, -397168608174629044995038354309212827772134532996812297024794261642880388984412901829816075333460332742485799702435273507540198562867022464], [0, 0, 38746283303305453862117581707296737820991636282086356547365938220873441301714656390730026032692896941946726618637700609629446251492348416, -2459224196615542215379883412373906666116189707066615360048625681328851908797780160444166817666679084268933446920840089227390396487349953024], [0, 0, 43050574206494559412373248701859946188779508560989940596040496948800793752535103320851283965058723075929202444527769258868323690189112448, -5447130630815432766766399168708174075454159347314404073451154638158561437047341277014127205556104404923510283002130313079347683058831731712], [0, 0, 20502546176100223456120256550838840598506487308677411289930647095050938671009829113535692860923277407566291410612566061063146376928931072, -5624307432081043358185592027844296657443368233960698674060744654451263634308466842949231921356053897933885801185134636132094488445824901632], [0, 0, 3538193354654251351432963489023341809738020271534677306269221402106167452418484272408634171336320753196798990354965068770559500475229184, -2761481873589104088598351000495012541703300275513817162241676669795015829488382319766230632509752544802825686803609770957711418017750778752], [0, 0, 0, -525454640166872362776335656275575048944991901050951578011375092083509294158305827499336686843127590608282665670748080744819311873806149120], [0, 0, 0, -3205156284292035982022572981378927574955686253232079403119858267167181744416332282561512466543290342280144268547448559704897167531470848]]
def E_11 : BPoly := [[0, 0, 285801049084748819604255178462637125239394910246776766905465983736334702082298843049502753574636648926605734220033043699599045046136320, 81833742035422448559619831093333675179425858218625265503617109796414468564417288388164309798455822697848781482054255950341678066763877632], [0, 0, 1704562414318765191777668412837959556943340957094705005114375601225392514023318158177545181754743573489096309456126155329918226268825152, 302477447824117630728410940794763590168156681892616839532347817883885529108782363920421995281239713403366363761862608654014697109706115456], [0, 0, 2044672387162314490739355095396413349630757039931314587418453733268274342375313513914394387851131102945068089603306848561518146804926464, 409764741329893186408236298079189925084888450713343870110291535637152265617566398135319290308043454290093121911220259406564737694494537856], [0, 0, 573632755261127628799687207760759966259563971664055372088910274651162262099001562118574724592672892502953652500197931487156947623433408, 238124858408813780954623390569349947523139211263140744274983068333269701118776278606233421902281444493485593732999583400447989129591557760], [0, 0, -52278266667170489766254653260330951667247021419330977120633841128054268335292636667777235078351285879623861867015805444042017958804224, 47696573947306282800082494613516104567110506863590908830397252308552378997896376547375405013112266240913369369517543445552163280704575616], [0, 0, 0, -1307248920309493915095707578073832859871077360197539363024988475036117047678579455796412063909614667996684732070133252004107197334682112]]
def E_12 : BPoly := [[0, 0, 534712773191698972738872280246248520066183838155390904569886390791499481597130408261131774399017676162796041975600336993960178440422117856, 322877708250476734107746173497519598050870584694039464083114856516852596033147680780518624539668194761896533128937222085462124401356039424], [0, 0, 2398893155678717668832426675362134396490170135039905258846022787627615315460229695588355344840321694486616696256981845860590301274395907520, 1630225817167034636797391556306328171952498287858508052198163926632218457613539657931208956403324745073217031798353228574192361104393233024], [0, 0, 4179691968341066403638691478249025490562727109683012542772065465928260857455494053848032947833404389504473158983065238930484547558433088736, 3215115664380844436911696850884777793116589252754898606199246614646679634934723973044170414171100911269897937177459595977079413122782908224], [0, 0, 3534682274810302403841373175583794405313605362223895390785788036438743634553291287357011226725425691455288144022023671878793884733516897280, 3108633731672508205074303566638826229794315631792797786199060033770217057214298247276263567057681968387064379381227188874027458661100783104], [0, 0, 1454590775287389158691713714340741693676480669554822522353823765412609715686939201923499204478818722750362087081585640073598866570403432192, 1484826607113877994257700307660359749432056988878239346483142912921298058665228083216831789690691252411937701257379963512390302305919201088], [0, 0, 237713460264742212685174119593021271609306044902828176627749691832952269817614728793110442307475513696445148598054012893563833444541697024, 290351840401296341598796578396828710490256162269376282673961689058686773557645111808621500114125687947568052862773933952826822005837757184], [0, 0, 2293373933607750289696497702934369107689924773402856563784893766941165091572047705813087161982111220718700836808314634904426883195863040, 6391409495640018193348369299325971637553255593504704305681265376291998752383279974573195173672042964117292478577569826114801941273624576]]
def E_13 : BPoly := [[0, 0, 13086445359359788154662455307923596651922049131894623970746806991972128069344186511231544247114325729402452496236642389094761581001323392, -836495414449221952530509307622552296163710475314808252317948098844862520697286740438098021365496445186865313995971746745518895424526563776], [0, 0, 45881568166782062915689310029712118353610873111154406878338244750020729777132102318544275010542960883460350559690254759132482652333303936, -5027261270790035192732003782437518462024130659104393064584353264248340867156236396202026764879688285240702046197820621692445277587548659520], [0, 0, 59492776639076455540934190843029780526204923512663930960756491984912569484332000942385111453272974215854430078472396253855918937851152512, -11524171193026834721612733642183499421092412262788344026711562582530280975473430185630791025057624258472820413333094988640345145119274463808], [0, 0, 33686630215245874953450272828617592599265424219443137169485477687651461914644440974063574863374368698937618462820597786693436242707686784, -12668001497559028467177943706569614808596288782599945595318529862670791896184759517496651192554879031624730825658611488079448964036288715712], [0, 0, 6988976383591694173542936707376333774749324686038989116320423460787494138100355838991194173530029637141086447801813902875238376188514816, -6701978056443214833102077183829958140938401563212013638165036248964322181478105864505062470002458650786475911342903598850326027727610873088], [0, 0, 0, -1379302525061838902644294750232791007319195386144450788206655511864863364698192380661789766365314485507722652029080060034572728432869539328], [0, 0, 0, -11920629491631055308922105603914419745090526533623530914991708444530450390365503786516207374302447926993885213541835570276901785295013888]]
def E_14 : BPoly := [[0, 0, 1301898001981576052355429876863019174050957604852155497733538640373238928503624925114582540172924412079645558328053516021731600124575360, 281116870638313174355378811092912987304199141550148471234240448522538691979852545758252379596947154582434123192275812012036007111790824192], [0, 0, 8702028048691383944038715476002867600963466303274775381429849469385648340645763091163265706370295009406663849865736252550661802343256000, 1077606588361441898648067899101699917003939977874789979013675481383844496284967401077703420189477413229623458889289897878383367399041933856], [0, 0, 10929205336016742496521573541892650709613235751852741820746862448118198803053726718390399784296426063436180429589038745018369609162098304, 1488625191444061777877891456747555326291812779925134660392042822492953389450356884976698255694861241310122223952121187721836506131962766912], [0, 0, 3372240489305423135539523982971809427698985989172129005688650095721626585905710642338384912864001608470290552450308592157313353067004992, 876903066365199301204410267384236646680209308229901001111541228806640342137409712531347119164688930875569893087196618251729490131672143264], [0, 0, -156834800001511469298763959780992855001741064257992931361901523384162805005877910003331705235053857638871585601047416332126053876412672, 182988500752252617286389204617371138862959928113523768257981132376564373410840532986963173009447785297533411784468754727760819758649737856], [0, 0, 0, -1779091892013630332818694028097111225177436515884080240952306798428383581327149887136731052910162915103593047620761668479524528310748160]]

def getE : ℕ → BPoly
  | 0 => E_0
  | 1 => E_1
  | 2 => E_2
  | 3 => E_3
  | 4 => E_4
  | 5 => E_5
  | 6 => E_6
  | 7 => E_7
  | 8 => E_8
  | 9 => E_9
  | 10 => E_10
  | 11 => E_11
  | 12 => E_12
  | 13 => E_13
  | 14 => E_14
  | _ => []

def ipow (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => Int.mul x (ipow x k)

lemma cast_ipow (x : ℤ) (k : ℕ) : ((ipow x k : ℤ) : ℝ) = (x : ℝ) ^ k := by
  induction k with
  | zero => simp [ipow]
  | succ m ih =>
    simp only [ipow, pow_succ']
    have hmul : ((Int.mul x (ipow x m) : ℤ) : ℝ) = (x : ℝ) * ((ipow x m : ℤ) : ℝ) := Int.cast_mul x (ipow x m)
    rw [hmul, ih]

def phiReal (h : ℕ) (n i j a b : ℝ) : ℝ :=
  match h with
  | 0 => 1
  | 1 => i + j - n * (a + b)
  | 2 => i ^ 0 * j ^ 0 * a ^ 0 * b ^ 1 + j ^ 0 * i ^ 0 * b ^ 0 * a ^ 1
  | 3 => i ^ 0 * j ^ 0 * a ^ 1 * b ^ 1 + j ^ 0 * i ^ 0 * b ^ 1 * a ^ 1
  | 4 => i ^ 0 * j ^ 1 * a ^ 0 * b ^ 0 + j ^ 0 * i ^ 1 * b ^ 0 * a ^ 0
  | 5 => i ^ 0 * j ^ 1 * a ^ 0 * b ^ 1 + j ^ 0 * i ^ 1 * b ^ 0 * a ^ 1
  | 6 => i ^ 0 * j ^ 1 * a ^ 1 * b ^ 0 + j ^ 0 * i ^ 1 * b ^ 1 * a ^ 0
  | 7 => i ^ 0 * j ^ 1 * a ^ 1 * b ^ 1 + j ^ 0 * i ^ 1 * b ^ 1 * a ^ 1
  | 8 => i ^ 0 * j ^ 2 * a ^ 0 * b ^ 0 + j ^ 0 * i ^ 2 * b ^ 0 * a ^ 0
  | 9 => i ^ 0 * j ^ 2 * a ^ 0 * b ^ 1 + j ^ 0 * i ^ 2 * b ^ 0 * a ^ 1
  | 10 => i ^ 0 * j ^ 2 * a ^ 1 * b ^ 0 + j ^ 0 * i ^ 2 * b ^ 1 * a ^ 0
  | 11 => i ^ 0 * j ^ 3 * a ^ 0 * b ^ 0 + j ^ 0 * i ^ 3 * b ^ 0 * a ^ 0
  | 12 => i ^ 1 * j ^ 1 * a ^ 0 * b ^ 0 + j ^ 1 * i ^ 1 * b ^ 0 * a ^ 0
  | 13 => i ^ 1 * j ^ 1 * a ^ 0 * b ^ 1 + j ^ 1 * i ^ 1 * b ^ 0 * a ^ 1
  | 14 => i ^ 1 * j ^ 2 * a ^ 0 * b ^ 0 + j ^ 1 * i ^ 2 * b ^ 0 * a ^ 0
  | _ => 0

def phiX (h : ℕ) (i j a b : ℤ) : UPoly :=
  match h with
  | 0 => [1]
  | 1 => [i + j - 4 * (a + b), -4 * (a + b)]
  | 2 => [ipow i 0 * ipow j 0 * ipow a 0 * ipow b 1 + ipow j 0 * ipow i 0 * ipow b 0 * ipow a 1]
  | 3 => [ipow i 0 * ipow j 0 * ipow a 1 * ipow b 1 + ipow j 0 * ipow i 0 * ipow b 1 * ipow a 1]
  | 4 => [ipow i 0 * ipow j 1 * ipow a 0 * ipow b 0 + ipow j 0 * ipow i 1 * ipow b 0 * ipow a 0]
  | 5 => [ipow i 0 * ipow j 1 * ipow a 0 * ipow b 1 + ipow j 0 * ipow i 1 * ipow b 0 * ipow a 1]
  | 6 => [ipow i 0 * ipow j 1 * ipow a 1 * ipow b 0 + ipow j 0 * ipow i 1 * ipow b 1 * ipow a 0]
  | 7 => [ipow i 0 * ipow j 1 * ipow a 1 * ipow b 1 + ipow j 0 * ipow i 1 * ipow b 1 * ipow a 1]
  | 8 => [ipow i 0 * ipow j 2 * ipow a 0 * ipow b 0 + ipow j 0 * ipow i 2 * ipow b 0 * ipow a 0]
  | 9 => [ipow i 0 * ipow j 2 * ipow a 0 * ipow b 1 + ipow j 0 * ipow i 2 * ipow b 0 * ipow a 1]
  | 10 => [ipow i 0 * ipow j 2 * ipow a 1 * ipow b 0 + ipow j 0 * ipow i 2 * ipow b 1 * ipow a 0]
  | 11 => [ipow i 0 * ipow j 3 * ipow a 0 * ipow b 0 + ipow j 0 * ipow i 3 * ipow b 0 * ipow a 0]
  | 12 => [ipow i 1 * ipow j 1 * ipow a 0 * ipow b 0 + ipow j 1 * ipow i 1 * ipow b 0 * ipow a 0]
  | 13 => [ipow i 1 * ipow j 1 * ipow a 0 * ipow b 1 + ipow j 1 * ipow i 1 * ipow b 0 * ipow a 1]
  | 14 => [ipow i 1 * ipow j 2 * ipow a 0 * ipow b 0 + ipow j 1 * ipow i 2 * ipow b 0 * ipow a 0]
  | _ => []

def phiFullX (h : ℕ) : UPoly :=
  match h with
  | 0 => [1]
  | 1 => []
  | 2 => [2]
  | 3 => [2]
  | 4 => [8, 8]
  | 5 => [8, 8]
  | 6 => [8, 8]
  | 7 => [8, 8]
  | 8 => [32, 64, 32]
  | 9 => [32, 64, 32]
  | 10 => [32, 64, 32]
  | 11 => [128, 384, 384, 128]
  | 12 => [32, 64, 32]
  | 13 => [32, 64, 32]
  | 14 => [128, 384, 384, 128]
  | _ => []

lemma evalU_phiX (h : ℕ) (n : ℝ) (i j a b : ℤ) :
    evalU (phiX h i j a b) (n / 4 - 1) = phiReal h n i j a b := by
  match h with
  | 0 => simp [phiX, phiReal, evalU]
  | 1 => simp [phiX, phiReal, evalU]; ring
  | 2 => simp [phiX, phiReal, evalU, cast_ipow]
  | 3 => simp [phiX, phiReal, evalU, cast_ipow]
  | 4 => simp [phiX, phiReal, evalU, cast_ipow]
  | 5 => simp [phiX, phiReal, evalU, cast_ipow]
  | 6 => simp [phiX, phiReal, evalU, cast_ipow]
  | 7 => simp [phiX, phiReal, evalU, cast_ipow]
  | 8 => simp [phiX, phiReal, evalU, cast_ipow]
  | 9 => simp [phiX, phiReal, evalU, cast_ipow]
  | 10 => simp [phiX, phiReal, evalU, cast_ipow]
  | 11 => simp [phiX, phiReal, evalU, cast_ipow]
  | 12 => simp [phiX, phiReal, evalU, cast_ipow]
  | 13 => simp [phiX, phiReal, evalU, cast_ipow]
  | 14 => simp [phiX, phiReal, evalU, cast_ipow]
  | _ + 15 => simp [phiX, phiReal, evalU]

lemma evalU_phiFullX (h : ℕ) (n : ℝ) :
    evalU (phiFullX h) (n / 4 - 1) = phiReal h n n n 1 1 := by
  match h with
  | 0 => simp [phiFullX, phiReal, evalU]
  | 1 => simp [phiFullX, phiReal, evalU]; ring
  | 2 => simp [phiFullX, phiReal, evalU]; ring
  | 3 => simp [phiFullX, phiReal, evalU]; ring
  | 4 => simp [phiFullX, phiReal, evalU]; ring
  | 5 => simp [phiFullX, phiReal, evalU]; ring
  | 6 => simp [phiFullX, phiReal, evalU]; ring
  | 7 => simp [phiFullX, phiReal, evalU]; ring
  | 8 => simp [phiFullX, phiReal, evalU]; ring
  | 9 => simp [phiFullX, phiReal, evalU]; ring
  | 10 => simp [phiFullX, phiReal, evalU]; ring
  | 11 => simp [phiFullX, phiReal, evalU]; ring
  | 12 => simp [phiFullX, phiReal, evalU]; ring
  | 13 => simp [phiFullX, phiReal, evalU]; ring
  | 14 => simp [phiFullX, phiReal, evalU]; ring
  | _ + 15 => simp [phiFullX, phiReal, evalU]

lemma phiReal_symm (h : ℕ) (n i j a b : ℝ) :
    phiReal h n j i b a = phiReal h n i j a b := by
  match h with
  | 0 => rfl
  | 1 => simp [phiReal]; ring
  | 2 => simp [phiReal]; ring
  | 3 => simp [phiReal]; ring
  | 4 => simp [phiReal]; ring
  | 5 => simp [phiReal]; ring
  | 6 => simp [phiReal]; ring
  | 7 => simp [phiReal]; ring
  | 8 => simp [phiReal]; ring
  | 9 => simp [phiReal]; ring
  | 10 => simp [phiReal]; ring
  | 11 => simp [phiReal]; ring
  | 12 => simp [phiReal]; ring
  | 13 => simp [phiReal]; ring
  | 14 => simp [phiReal]; ring
  | _ + 15 => rfl

noncomputable def barrierReal (n r i j a b : ℝ) : ℝ :=
  ∑ h ∈ Finset.range 15, phiReal h n i j a b * evalB (getE h) (n / 4 - 1) (r - 1)

lemma barrierReal_symm (n r i j a b : ℝ) :
    barrierReal n r j i b a = barrierReal n r i j a b := by
  unfold barrierReal
  apply Finset.sum_congr rfl
  intro h _
  rw [phiReal_symm]

lemma isDegLe_pow_id (k : ℕ) : IsDegLe k (fun t : ℝ => t ^ k) := by
  simpa using isDegLe_pow_add_const k 0

lemma isDegLe3_phiReal_i (h : ℕ) (n j a b : ℝ) : IsDegLe 3 (fun i => phiReal h n i j a b) := by
  match h with
  | 0 => exact isDegLe_const 3 1
  | 1 =>
    have : (fun i => phiReal 1 n i j a b) = (fun i => i + (j - n * (a + b))) := by funext i; simp [phiReal]; ring
    rw [this]; exact isDegLe_add (isDegLe_id 3 (by omega)) (isDegLe_const 3 _)
  | 2 =>
    have : (fun i => phiReal 2 n i j a b) = (fun i => (j ^ 0 * a ^ 0 * b ^ 1) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 1) * i ^ 0) := by funext i; simp [phiReal]
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0)))
  | 3 =>
    have : (fun i => phiReal 3 n i j a b) = (fun i => (j ^ 0 * a ^ 1 * b ^ 1) * i ^ 0 + (j ^ 0 * b ^ 1 * a ^ 1) * i ^ 0) := by funext i; simp [phiReal]
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0)))
  | 4 =>
    have : (fun i => phiReal 4 n i j a b) = (fun i => (j ^ 1 * a ^ 0 * b ^ 0) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 0) * i ^ 1) := by funext i; simp [phiReal]
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 5 =>
    have : (fun i => phiReal 5 n i j a b) = (fun i => (j ^ 1 * a ^ 0 * b ^ 1) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 1) * i ^ 1) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 6 =>
    have : (fun i => phiReal 6 n i j a b) = (fun i => (j ^ 1 * a ^ 1 * b ^ 0) * i ^ 0 + (j ^ 0 * b ^ 1 * a ^ 0) * i ^ 1) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 7 =>
    have : (fun i => phiReal 7 n i j a b) = (fun i => (j ^ 1 * a ^ 1 * b ^ 1) * i ^ 0 + (j ^ 0 * b ^ 1 * a ^ 1) * i ^ 1) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 8 =>
    have : (fun i => phiReal 8 n i j a b) = (fun i => (j ^ 2 * a ^ 0 * b ^ 0) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 0) * i ^ 2) := by funext i; simp [phiReal]
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 2)))
  | 9 =>
    have : (fun i => phiReal 9 n i j a b) = (fun i => (j ^ 2 * a ^ 0 * b ^ 1) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 1) * i ^ 2) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 2)))
  | 10 =>
    have : (fun i => phiReal 10 n i j a b) = (fun i => (j ^ 2 * a ^ 1 * b ^ 0) * i ^ 0 + (j ^ 0 * b ^ 1 * a ^ 0) * i ^ 2) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 2)))
  | 11 =>
    have : (fun i => phiReal 11 n i j a b) = (fun i => (j ^ 3 * a ^ 0 * b ^ 0) * i ^ 0 + (j ^ 0 * b ^ 0 * a ^ 0) * i ^ 3) := by funext i; simp [phiReal]
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 0))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 3)))
  | 12 =>
    have : (fun i => phiReal 12 n i j a b) = (fun i => (j ^ 1 * a ^ 0 * b ^ 0) * i ^ 1 + (j ^ 1 * b ^ 0 * a ^ 0) * i ^ 1) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 13 =>
    have : (fun i => phiReal 13 n i j a b) = (fun i => (j ^ 1 * a ^ 0 * b ^ 1) * i ^ 1 + (j ^ 1 * b ^ 0 * a ^ 1) * i ^ 1) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1)))
  | 14 =>
    have : (fun i => phiReal 14 n i j a b) = (fun i => (j ^ 2 * a ^ 0 * b ^ 0) * i ^ 1 + (j ^ 1 * b ^ 0 * a ^ 0) * i ^ 2) := by funext i; simp [phiReal]; ring
    rw [this]
    exact isDegLe_add (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 1))) (isDegLe_smul _ (isDegLe_mono (by omega) (isDegLe_pow_id 2)))
  | _ + 15 => exact isDegLe_const 3 0

lemma isDegLe3_barrierReal_i (n r j a b : ℝ) : IsDegLe 3 (fun i => barrierReal n r i j a b) := by
  unfold barrierReal
  have hsum : ∀ k : ℕ, IsDegLe 3 (fun i => ∑ h ∈ Finset.range k, phiReal h n i j a b * evalB (getE h) (n / 4 - 1) (r - 1)) := by
    intro k
    induction k with
    | zero => simpa using isDegLe_const 3 0
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      have hterm : IsDegLe 3 (fun i => evalB (getE m) (n / 4 - 1) (r - 1) * phiReal m n i j a b) :=
        isDegLe_smul _ (isDegLe3_phiReal_i m n j a b)
      have hterm' : IsDegLe 3 (fun i => phiReal m n i j a b * evalB (getE m) (n / 4 - 1) (r - 1)) := by
        convert hterm using 1; funext i; ring
      exact isDegLe_add ih hterm'
  exact hsum 15

lemma isDegLe3_barrierReal_j (n r i a b : ℝ) : IsDegLe 3 (fun j => barrierReal n r i j a b) := by
  have : (fun j => barrierReal n r i j a b) = (fun j => barrierReal n r j i b a) := by
    funext j; exact (barrierReal_symm n r i j a b).symm
  rw [this]
  exact isDegLe3_barrierReal_i n r i b a

lemma isDegLe5_polyDrift_i (n r j a b : ℝ) :
    IsDegLe 5 (fun i => polyDrift n r (barrierReal n r) i j a b) := by
  have hB0 : IsDegLe 3 (fun i => barrierReal n r i j a b) := isDegLe3_barrierReal_i n r j a b
  have hBp1 : IsDegLe 3 (fun i => barrierReal n r (i + 1) j a b) := isDegLe_comp_add_const hB0 1
  have hBm1 : IsDegLe 3 (fun i => barrierReal n r (i - 1) j a b) := by
    simpa [sub_eq_add_neg] using isDegLe_comp_add_const hB0 (-1)
  have hBjp1 : IsDegLe 3 (fun i => barrierReal n r i (j + 1) a b) := isDegLe3_barrierReal_i n r (j + 1) a b
  have hBjm1 : IsDegLe 3 (fun i => barrierReal n r i (j - 1) a b) := isDegLe3_barrierReal_i n r (j - 1) a b
  have hBap1 : IsDegLe 3 (fun i => barrierReal n r i j (a + 1) b) := isDegLe3_barrierReal_i n r j (a + 1) b
  have hBam1 : IsDegLe 3 (fun i => barrierReal n r i j (a - 1) b) := isDegLe3_barrierReal_i n r j (a - 1) b
  have hBbp1 : IsDegLe 3 (fun i => barrierReal n r i j a (b + 1)) := isDegLe3_barrierReal_i n r j a (b + 1)
  have hBbm1 : IsDegLe 3 (fun i => barrierReal n r i j a (b - 1)) := isDegLe3_barrierReal_i n r j a (b - 1)
  have hid1 : IsDegLe 1 (fun i : ℝ => i) := isDegLe_id 1 le_rfl
  have hlin : ∀ c₀ c₁ : ℝ, IsDegLe 1 (fun i : ℝ => c₀ + c₁ * i) := fun c₀ c₁ =>
    isDegLe_add (isDegLe_const 1 c₀) (isDegLe_smul c₁ hid1)
  have hlin2 : ∀ c₀ c₁ : ℝ, IsDegLe 2 (fun i : ℝ => c₀ + c₁ * i) := fun c₀ c₁ =>
    isDegLe_mono (by omega) (hlin c₀ c₁)
  have hni : IsDegLe 1 (fun i : ℝ => n - i) := isDegLe_sub (isDegLe_const 1 n) hid1
  have hgA : IsDegLe 2 (fun i : ℝ => (n - i) * ((n + 1) * (i + j) + 2 * n * a)) :=
    isDegLe_mul hni (isDegLe_add (isDegLe_smul (n + 1) (isDegLe_add hid1 (isDegLe_const 1 j))) (isDegLe_const 1 _))
  have hlA : IsDegLe 2 (fun i : ℝ => i * ((n + 1) * (2 * n - (i + j)) + 2 * n * (1 - a))) :=
    isDegLe_mul hid1 (isDegLe_add (isDegLe_smul (n + 1) (isDegLe_sub (isDegLe_const 1 (2 * n)) (isDegLe_add hid1 (isDegLe_const 1 j)))) (isDegLe_const 1 _))
  have hgB : IsDegLe 2 (fun i : ℝ => (n - j) * ((n + 1) * (i + j) + 2 * n * b)) :=
    isDegLe_mono (by omega) (isDegLe_smul (n - j) (isDegLe_add (isDegLe_smul (n + 1) (isDegLe_add hid1 (isDegLe_const 1 j))) (isDegLe_const 1 _)))
  have hlB : IsDegLe 2 (fun i : ℝ => j * ((n + 1) * (2 * n - (i + j)) + 2 * n * (1 - b))) :=
    isDegLe_mono (by omega) (isDegLe_smul j (isDegLe_add (isDegLe_smul (n + 1) (isDegLe_sub (isDegLe_const 1 (2 * n)) (isDegLe_add hid1 (isDegLe_const 1 j)))) (isDegLe_const 1 _)))
  have hga : IsDegLe 2 (fun i : ℝ => (1 - a) * ((n + 1) * i + 2 * n * b)) :=
    isDegLe_mono (by omega) (isDegLe_smul (1 - a) (isDegLe_add (isDegLe_smul (n + 1) hid1) (isDegLe_const 1 _)))
  have hla : IsDegLe 2 (fun i : ℝ => a * ((n + 1) * (n - i) + 2 * n * (1 - b))) :=
    isDegLe_mono (by omega) (isDegLe_smul a (isDegLe_add (isDegLe_smul (n + 1) hni) (isDegLe_const 1 _)))
  have hgb : IsDegLe 2 (fun _ : ℝ => (1 - b) * ((n + 1) * j + 2 * n * a)) := isDegLe_const 2 _
  have hlb : IsDegLe 2 (fun _ : ℝ => b * ((n + 1) * (n - j) + 2 * n * (1 - a))) := isDegLe_const 2 _
  unfold polyDrift
  exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
    (isDegLe_mul hgA (isDegLe_sub hBp1 (isDegLe_smul r hB0)))
    (isDegLe_mul hlA (isDegLe_sub (isDegLe_smul r hBm1) hB0)))
    (isDegLe_mul hgB (isDegLe_sub hBjp1 (isDegLe_smul r hB0))))
    (isDegLe_mul hlB (isDegLe_sub (isDegLe_smul r hBjm1) hB0)))
    (isDegLe_mul hga (isDegLe_sub hBap1 (isDegLe_smul r hB0))))
    (isDegLe_mul hla (isDegLe_sub (isDegLe_smul r hBam1) hB0)))
    (isDegLe_mul hgb (isDegLe_sub hBbp1 (isDegLe_smul r hB0))))
    (isDegLe_mul hlb (isDegLe_sub (isDegLe_smul r hBbm1) hB0))

lemma polyDrift_barrierReal_symm (n r i j a b : ℝ) :
    polyDrift n r (barrierReal n r) j i b a = polyDrift n r (barrierReal n r) i j a b := by
  unfold polyDrift
  simp only [barrierReal_symm n r j i b a, barrierReal_symm n r (j + 1) i b a,
    barrierReal_symm n r (j - 1) i b a, barrierReal_symm n r j (i + 1) b a,
    barrierReal_symm n r j (i - 1) b a, barrierReal_symm n r j i (b + 1) a,
    barrierReal_symm n r j i (b - 1) a, barrierReal_symm n r j i b (a + 1),
    barrierReal_symm n r j i b (a - 1)]
  ring

lemma isDegLe5_polyDrift_j (n r i a b : ℝ) :
    IsDegLe 5 (fun j => polyDrift n r (barrierReal n r) i j a b) := by
  have : (fun j => polyDrift n r (barrierReal n r) i j a b) =
      (fun j => polyDrift n r (barrierReal n r) j i b a) := by
    funext j; exact (polyDrift_barrierReal_symm n r i j a b).symm
  rw [this]
  exact isDegLe5_polyDrift_i n r i b a

-- Linearity of polyDrift, diff5R, and applyTR:
lemma polyDrift_sum {ι : Type*} (s : Finset ι) (n r : ℝ)
    (B : ι → ℝ → ℝ → ℝ → ℝ → ℝ) (i j a b : ℝ) :
    polyDrift n r (fun i' j' a' b' => ∑ h ∈ s, B h i' j' a' b') i j a b =
      ∑ h ∈ s, polyDrift n r (B h) i j a b := by
  unfold polyDrift
  dsimp only
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma polyDrift_mul_const (n r c : ℝ) (B : ℝ → ℝ → ℝ → ℝ → ℝ) (i j a b : ℝ) :
    polyDrift n r (fun i' j' a' b' => B i' j' a' b' * c) i j a b =
      polyDrift n r B i j a b * c := by
  unfold polyDrift; ring

lemma diff5R_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    diff5R (fun t => ∑ h ∈ s, f h t) = ∑ h ∈ s, diff5R (f h) := by
  unfold diff5R
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma diff5R_mul_const (c : ℝ) (f : ℝ → ℝ) :
    diff5R (fun t => f t * c) = diff5R f * c := by
  unfold diff5R; ring

lemma applyTR_sum {ι : Type*} (s : Finset ι) (u : ℕ) (n : ℝ) (f : ι → ℝ → ℝ) :
    applyTR u n (fun t => ∑ h ∈ s, f h t) = ∑ h ∈ s, applyTR u n (f h) := by
  match u with
  | 0 => simp only [applyTR, Finset.mul_sum]
  | 1 => simp only [applyTR, Finset.mul_sum, Finset.sum_add_distrib]
  | 2 => simp only [applyTR, Finset.mul_sum, Finset.sum_add_distrib]
  | 3 => simp only [applyTR, Finset.mul_sum, Finset.sum_add_distrib]
  | _ + 4 => simp only [applyTR, Finset.mul_sum, Finset.sum_add_distrib]

lemma applyTR_mul_const (u : ℕ) (n c : ℝ) (f : ℝ → ℝ) :
    applyTR u n (fun t => f t * c) = applyTR u n f * c := by
  match u with
  | 0 => simp only [applyTR]; ring
  | 1 => simp only [applyTR]; ring
  | 2 => simp only [applyTR]; ring
  | 3 => simp only [applyTR]; ring
  | _ + 4 => simp only [applyTR]; ring

lemma applyTR_comm (u v : ℕ) (n : ℝ) (F : ℝ → ℝ → ℝ) :
    applyTR v n (fun j => applyTR u n (fun i => F i j)) =
      applyTR u n (fun i => applyTR v n (fun j => F i j)) := by
  match u, v with
  | 0, 0 => simp only [applyTR]
  | 0, 1 => simp only [applyTR]; ring
  | 0, 2 => simp only [applyTR]; ring
  | 0, 3 => simp only [applyTR]; ring
  | 0, _ + 4 => simp only [applyTR]; ring
  | 1, 0 => simp only [applyTR]; ring
  | 1, 1 => simp only [applyTR]; ring
  | 1, 2 => simp only [applyTR]; ring
  | 1, 3 => simp only [applyTR]; ring
  | 1, _ + 4 => simp only [applyTR]; ring
  | 2, 0 => simp only [applyTR]; ring
  | 2, 1 => simp only [applyTR]; ring
  | 2, 2 => simp only [applyTR]; ring
  | 2, 3 => simp only [applyTR]; ring
  | 2, _ + 4 => simp only [applyTR]; ring
  | 3, 0 => simp only [applyTR]; ring
  | 3, 1 => simp only [applyTR]; ring
  | 3, 2 => simp only [applyTR]; ring
  | 3, 3 => simp only [applyTR]; ring
  | 3, _ + 4 => simp only [applyTR]; ring
  | _ + 4, 0 => simp only [applyTR]; ring
  | _ + 4, 1 => simp only [applyTR]; ring
  | _ + 4, 2 => simp only [applyTR]; ring
  | _ + 4, 3 => simp only [applyTR]; ring
  | _ + 4, _ + 4 => simp only [applyTR]; ring

-- Fast linearity-factored BPoly drift and control evaluators:
def nP1X : UPoly := [5, 4]
def twoNX : UPoly := [8, 8]

def driftPQ (h : ℕ) (i j a b : ℤ) : UPoly × UPoly :=
  let st := phiX h i j a b
  let gA := uMul [4 - i, 4] (uAdd (uScale (i + j) nP1X) (uScale a twoNX))
  let lA := uScale i (uAdd (uMul nP1X [8 - (i + j), 8]) (uScale (1 - a) twoNX))
  let gB := uMul [4 - j, 4] (uAdd (uScale (i + j) nP1X) (uScale b twoNX))
  let lB := uScale j (uAdd (uMul nP1X [8 - (i + j), 8]) (uScale (1 - b) twoNX))
  let ga := uScale (1 - a) (uAdd (uScale i nP1X) (uScale b twoNX))
  let la := uScale a (uAdd (uMul nP1X [4 - i, 4]) (uScale (1 - b) twoNX))
  let gb := uScale (1 - b) (uAdd (uScale j nP1X) (uScale a twoNX))
  let lb := uScale b (uAdd (uMul nP1X [4 - j, 4]) (uScale (1 - a) twoNX))
  let n1 := phiX h (i + 1) j a b
  let n2 := phiX h (i - 1) j a b
  let n3 := phiX h i (j + 1) a b
  let n4 := phiX h i (j - 1) a b
  let n5 := phiX h i j (a + 1) b
  let n6 := phiX h i j (a - 1) b
  let n7 := phiX h i j a (b + 1)
  let n8 := phiX h i j a (b - 1)
  let p1 := uMul gA (uSub n1 st)
  let p2 := uMul lA (uSub n2 st)
  let p3 := uMul gB (uSub n3 st)
  let p4 := uMul lB (uSub n4 st)
  let p5 := uMul ga (uSub n5 st)
  let p6 := uMul la (uSub n6 st)
  let p7 := uMul gb (uSub n7 st)
  let p8 := uMul lb (uSub n8 st)
  let qGain := uNeg (uMul (uAdd (uAdd gA gB) (uAdd ga gb)) st)
  let qLoss := uAdd (uAdd (uMul lA n2) (uMul lB n4)) (uAdd (uMul la n6) (uMul lb n8))
  (uAdd (uAdd (uAdd p1 p2) (uAdd p3 p4)) (uAdd (uAdd p5 p6) (uAdd p7 p8)), uAdd qGain qLoss)

lemma evalU_driftPQ (h : ℕ) (n r : ℝ) (i j a b : ℤ) :
    evalU (driftPQ h i j a b).1 (n / 4 - 1) + (r - 1) * evalU (driftPQ h i j a b).2 (n / 4 - 1) =
      polyDrift n r (phiReal h n) i j a b := by
  unfold driftPQ polyDrift
  dsimp only
  simp only [evalU_uAdd, evalU_uSub, evalU_uMul, evalU_uScale, evalU_uNeg, evalU_phiX]
  simp only [nP1X, twoNX, evalU, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  ring

def TX : ℕ → ℕ → UPoly
  | 0, 0 => [24]
  | 1, 0 => [0, -24]
  | 1, 1 => [24, 24]
  | 2, 0 => [0, 8, 32]
  | 2, 1 => [0, -64, -64]
  | 2, 2 => [24, 56, 32]
  | 3, 0 => [0, -8, -48, -64]
  | 3, 1 => [0, 48, 240, 192]
  | 3, 2 => [0, -144, -336, -192]
  | 3, 3 => [24, 104, 144, 64]
  | 4, 0 => [0, 24, 176, 384, 256]
  | 4, 1 => [0, -128, -896, -1792, -1024]
  | 4, 2 => [0, 288, 1824, 3072, 1536]
  | 4, 3 => [0, -384, -1664, -2304, -1024]
  | 4, 4 => [24, 200, 560, 640, 256]
  | _, _ => []

def upAdd (p q : UPoly × UPoly) : UPoly × UPoly := (uAdd p.1 q.1, uAdd p.2 q.2)
def upSub (p q : UPoly × UPoly) : UPoly × UPoly := (uSub p.1 q.1, uSub p.2 q.2)
def upScale (c : ℤ) (p : UPoly × UPoly) : UPoly × UPoly := (uScale c p.1, uScale c p.2)
def upMulX (w : UPoly) (p : UPoly × UPoly) : UPoly × UPoly := (uMul w p.1, uMul w p.2)

def applyTXPair (u : ℕ) (f : ℤ → UPoly × UPoly) : UPoly × UPoly :=
  match u with
  | 0 => upMulX (TX 0 0) (f 0)
  | 1 => upAdd (upMulX (TX 1 0) (f 0)) (upMulX (TX 1 1) (f 1))
  | 2 => upAdd (upAdd (upMulX (TX 2 0) (f 0)) (upMulX (TX 2 1) (f 1))) (upMulX (TX 2 2) (f 2))
  | 3 => upAdd (upAdd (upMulX (TX 3 0) (f 0)) (upMulX (TX 3 1) (f 1))) (upAdd (upMulX (TX 3 2) (f 2)) (upMulX (TX 3 3) (f 3)))
  | _ => upAdd (upAdd (upAdd (upMulX (TX 4 0) (f 0)) (upMulX (TX 4 1) (f 1))) (upAdd (upMulX (TX 4 2) (f 2)) (upMulX (TX 4 3) (f 3)))) (upMulX (TX 4 4) (f 4))

def diff5Pair (f : ℤ → UPoly × UPoly) : UPoly × UPoly :=
  upAdd (upAdd (upSub (f 5) (upScale 5 (f 4))) (upSub (upScale 10 (f 3)) (upScale 10 (f 2))))
    (upSub (upScale 5 (f 1)) (f 0))

lemma evalU_applyTXPair (u : ℕ) (n r : ℝ) (f : ℤ → UPoly × UPoly) (g : ℝ → ℝ)
    (hfg : ∀ k : ℤ, evalU (f k).1 (n / 4 - 1) + (r - 1) * evalU (f k).2 (n / 4 - 1) = g k) :
    evalU (applyTXPair u f).1 (n / 4 - 1) + (r - 1) * evalU (applyTXPair u f).2 (n / 4 - 1) =
      applyTR u n g := by
  have h0 := hfg 0; have h1 := hfg 1; have h2 := hfg 2; have h3 := hfg 3; have h4 := hfg 4
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h0 h1 h2 h3 h4
  unfold applyTXPair applyTR
  match u with
  | 0 =>
    simp only [upMulX, evalU_uMul, TX, evalU, ← h0]; ring
  | 1 =>
    simp only [upAdd, upMulX, evalU_uAdd, evalU_uMul, TX, fallR, evalU, ← h0, ← h1]; ring
  | 2 =>
    simp only [upAdd, upMulX, evalU_uAdd, evalU_uMul, TX, fallR, evalU, ← h0, ← h1, ← h2]; ring
  | 3 =>
    simp only [upAdd, upMulX, evalU_uAdd, evalU_uMul, TX, fallR, evalU, ← h0, ← h1, ← h2, ← h3]; ring
  | _ + 4 =>
    simp only [upAdd, upMulX, evalU_uAdd, evalU_uMul, TX, fallR, evalU, ← h0, ← h1, ← h2, ← h3, ← h4]; ring

lemma evalU_diff5Pair (n r : ℝ) (f : ℤ → UPoly × UPoly) (g : ℝ → ℝ)
    (hfg : ∀ k : ℤ, evalU (f k).1 (n / 4 - 1) + (r - 1) * evalU (f k).2 (n / 4 - 1) = g k) :
    evalU (diff5Pair f).1 (n / 4 - 1) + (r - 1) * evalU (diff5Pair f).2 (n / 4 - 1) =
      diff5R g := by
  have h0 := hfg 0; have h1 := hfg 1; have h2 := hfg 2
  have h3 := hfg 3; have h4 := hfg 4; have h5 := hfg 5
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h0 h1 h2 h3 h4 h5
  unfold diff5Pair diff5R
  simp only [upAdd, upSub, upScale, evalU_uAdd, evalU_uSub, evalU_uScale, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  norm_num; ring

def sumH (f : ℕ → BPoly) : ℕ → BPoly
  | 0 => []
  | k + 1 => bAdd (sumH f k) (f k)

lemma evalB_sumH (f : ℕ → BPoly) (k : ℕ) (x y : ℝ) :
    evalB (sumH f k) x y = ∑ h ∈ Finset.range k, evalB (f h) x y := by
  induction k with
  | zero => simp [sumH, evalB]
  | succ m ih => simp [sumH, evalB_bAdd, Finset.sum_range_succ, ih]

def combinePairE (h : ℕ) (pq : UPoly × UPoly) : BPoly :=
  let pT := uTrim pq.1
  let qT := uTrim pq.2
  bAdd (bMulX pT (getE h)) (bMulY1 (bMulX qT (getE h)))

lemma evalB_combinePairE (h : ℕ) (pq : UPoly × UPoly) (x y : ℝ) :
    evalB (combinePairE h pq) x y =
      (evalU pq.1 x + y * evalU pq.2 x) * evalB (getE h) x y := by
  unfold combinePairE
  simp only [evalB_bAdd, evalB_bMulY1, evalB_bMulX, evalU_uTrim]
  ring

def ctrlFast (a b : ℤ) (u v : ℕ) : BPoly :=
  sumH (fun h => combinePairE h (applyTXPair v (fun j => applyTXPair u (fun i => driftPQ h i j a b)))) 15

def d5iFast (a b j : ℤ) : BPoly :=
  sumH (fun h => combinePairE h (diff5Pair (fun i => driftPQ h i j a b))) 15

def d5jFast (a b i : ℤ) : BPoly :=
  sumH (fun h => combinePairE h (diff5Pair (fun j => driftPQ h i j a b))) 15

lemma evalB_ctrlFast (n r : ℝ) (a b : ℤ) (u v : ℕ) :
    evalB (ctrlFast a b u v) (n / 4 - 1) (r - 1) =
      applyTR v n (fun j => applyTR u n (fun i => polyDrift n r (barrierReal n r) i j a b)) := by
  unfold ctrlFast
  rw [evalB_sumH]
  have hlin : ∀ i j : ℝ, polyDrift n r (barrierReal n r) i j a b =
      ∑ h ∈ Finset.range 15, polyDrift n r (phiReal h n) i j a b * evalB (getE h) (n / 4 - 1) (r - 1) := by
    intro i j
    unfold barrierReal
    rw [polyDrift_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact polyDrift_mul_const n r _ (phiReal h n) i j a b
  simp_rw [hlin, applyTR_sum, applyTR_mul_const]
  apply Finset.sum_congr rfl
  intro h _
  rw [evalB_combinePairE]
  congr 1
  apply evalU_applyTXPair v n r _ _
  intro j
  apply evalU_applyTXPair u n r _ _
  intro i
  exact evalU_driftPQ h n r i j a b

lemma evalB_d5iFast (n r : ℝ) (a b j : ℤ) :
    evalB (d5iFast a b j) (n / 4 - 1) (r - 1) =
      diff5R (fun i => polyDrift n r (barrierReal n r) i j a b) := by
  unfold d5iFast
  rw [evalB_sumH]
  have hlin : ∀ i : ℝ, polyDrift n r (barrierReal n r) i j a b =
      ∑ h ∈ Finset.range 15, polyDrift n r (phiReal h n) i j a b * evalB (getE h) (n / 4 - 1) (r - 1) := by
    intro i
    unfold barrierReal
    rw [polyDrift_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact polyDrift_mul_const n r _ (phiReal h n) i j a b
  simp_rw [hlin, diff5R_sum, diff5R_mul_const]
  apply Finset.sum_congr rfl
  intro h _
  rw [evalB_combinePairE]
  congr 1
  apply evalU_diff5Pair n r _ _
  intro i
  exact evalU_driftPQ h n r i j a b

lemma evalB_d5jFast (n r : ℝ) (a b i : ℤ) :
    evalB (d5jFast a b i) (n / 4 - 1) (r - 1) =
      diff5R (fun j => polyDrift n r (barrierReal n r) i j a b) := by
  unfold d5jFast
  rw [evalB_sumH]
  have hlin : ∀ j : ℝ, polyDrift n r (barrierReal n r) i j a b =
      ∑ h ∈ Finset.range 15, polyDrift n r (phiReal h n) i j a b * evalB (getE h) (n / 4 - 1) (r - 1) := by
    intro j
    unfold barrierReal
    rw [polyDrift_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact polyDrift_mul_const n r _ (phiReal h n) i j a b
  simp_rw [hlin, diff5R_sum, diff5R_mul_const]
  apply Finset.sum_congr rfl
  intro h _
  rw [evalB_combinePairE]
  congr 1
  apply evalU_diff5Pair n r _ _
  intro j
  exact evalU_driftPQ h n r i j a b

-- Boundary polynomials for `n ≥ 4`:
def b0Poly : BPoly := sumH (fun h => bMulX (phiX h 0 0 0 0) (getE h)) 15
def bNPoly : BPoly := sumH (fun h => bMulX (phiFullX h) (getE h)) 15
def bcPoly : BPoly := sumH (fun h => bMulX (phiX h 1 0 0 0) (getE h)) 15
def btPoly : BPoly := sumH (fun h => bMulX (phiX h 0 0 1 0) (getE h)) 15
def initGapPoly : BPoly := bSub (bAdd (bMulX [4, 4] bcPoly) btPoly) (bMulX [5, 4] b0Poly)

lemma ok_b0_pos : bStrictAtX0 b0Poly = true := by decide
lemma ok_b0_ge_bN : bAllNonneg (bSub b0Poly bNPoly) = true := by decide
lemma ok_initGap_pos : bStrictAtX0 initGapPoly = true := by decide

-- Kernel-verified 5th-difference vanishing and 55 symmetry-reduced hypergeometric controls:
lemma ok_d5i_00 : (bIsZero (d5iFast 0 0 0) && bIsZero (d5iFast 0 0 1) && bIsZero (d5iFast 0 0 2) && bIsZero (d5iFast 0 0 3) && bIsZero (d5iFast 0 0 4) && bIsZero (d5iFast 0 0 5)) = true := by decide
lemma ok_d5j_00 : (bIsZero (d5jFast 0 0 0) && bIsZero (d5jFast 0 0 1) && bIsZero (d5jFast 0 0 2) && bIsZero (d5jFast 0 0 3) && bIsZero (d5jFast 0 0 4)) = true := by decide
lemma ok_c_00_u0 : (bAllNonneg (ctrlFast 0 0 0 0) && bAllNonneg (ctrlFast 0 0 0 1) && bAllNonneg (ctrlFast 0 0 0 2) && bAllNonneg (ctrlFast 0 0 0 3) && bAllNonneg (ctrlFast 0 0 0 4)) = true := by decide
lemma ok_c_00_u1 : (bAllNonneg (ctrlFast 0 0 1 1) && bAllNonneg (ctrlFast 0 0 1 2) && bAllNonneg (ctrlFast 0 0 1 3) && bAllNonneg (ctrlFast 0 0 1 4)) = true := by decide
lemma ok_c_00_u2 : (bAllNonneg (ctrlFast 0 0 2 2) && bAllNonneg (ctrlFast 0 0 2 3) && bAllNonneg (ctrlFast 0 0 2 4)) = true := by decide
lemma ok_c_00_u3 : (bAllNonneg (ctrlFast 0 0 3 3) && bAllNonneg (ctrlFast 0 0 3 4)) = true := by decide
lemma ok_c_00_u4 : (bAllNonneg (ctrlFast 0 0 4 4)) = true := by decide
lemma ok_d5i_01 : (bIsZero (d5iFast 0 1 0) && bIsZero (d5iFast 0 1 1) && bIsZero (d5iFast 0 1 2) && bIsZero (d5iFast 0 1 3) && bIsZero (d5iFast 0 1 4) && bIsZero (d5iFast 0 1 5)) = true := by decide
lemma ok_d5j_01 : (bIsZero (d5jFast 0 1 0) && bIsZero (d5jFast 0 1 1) && bIsZero (d5jFast 0 1 2) && bIsZero (d5jFast 0 1 3) && bIsZero (d5jFast 0 1 4)) = true := by decide
lemma ok_c_01_u0 : (bAllNonneg (ctrlFast 0 1 0 0) && bAllNonneg (ctrlFast 0 1 0 1) && bAllNonneg (ctrlFast 0 1 0 2) && bAllNonneg (ctrlFast 0 1 0 3) && bAllNonneg (ctrlFast 0 1 0 4)) = true := by decide
lemma ok_c_01_u1 : (bAllNonneg (ctrlFast 0 1 1 0) && bAllNonneg (ctrlFast 0 1 1 1) && bAllNonneg (ctrlFast 0 1 1 2) && bAllNonneg (ctrlFast 0 1 1 3) && bAllNonneg (ctrlFast 0 1 1 4)) = true := by decide
lemma ok_c_01_u2 : (bAllNonneg (ctrlFast 0 1 2 0) && bAllNonneg (ctrlFast 0 1 2 1) && bAllNonneg (ctrlFast 0 1 2 2) && bAllNonneg (ctrlFast 0 1 2 3) && bAllNonneg (ctrlFast 0 1 2 4)) = true := by decide
lemma ok_c_01_u3 : (bAllNonneg (ctrlFast 0 1 3 0) && bAllNonneg (ctrlFast 0 1 3 1) && bAllNonneg (ctrlFast 0 1 3 2) && bAllNonneg (ctrlFast 0 1 3 3) && bAllNonneg (ctrlFast 0 1 3 4)) = true := by decide
lemma ok_c_01_u4 : (bAllNonneg (ctrlFast 0 1 4 0) && bAllNonneg (ctrlFast 0 1 4 1) && bAllNonneg (ctrlFast 0 1 4 2) && bAllNonneg (ctrlFast 0 1 4 3) && bAllNonneg (ctrlFast 0 1 4 4)) = true := by decide
lemma ok_d5i_11 : (bIsZero (d5iFast 1 1 0) && bIsZero (d5iFast 1 1 1) && bIsZero (d5iFast 1 1 2) && bIsZero (d5iFast 1 1 3) && bIsZero (d5iFast 1 1 4) && bIsZero (d5iFast 1 1 5)) = true := by decide
lemma ok_d5j_11 : (bIsZero (d5jFast 1 1 0) && bIsZero (d5jFast 1 1 1) && bIsZero (d5jFast 1 1 2) && bIsZero (d5jFast 1 1 3) && bIsZero (d5jFast 1 1 4)) = true := by decide
lemma ok_c_11_u0 : (bAllNonneg (ctrlFast 1 1 0 0) && bAllNonneg (ctrlFast 1 1 0 1) && bAllNonneg (ctrlFast 1 1 0 2) && bAllNonneg (ctrlFast 1 1 0 3) && bAllNonneg (ctrlFast 1 1 0 4)) = true := by decide
lemma ok_c_11_u1 : (bAllNonneg (ctrlFast 1 1 1 1) && bAllNonneg (ctrlFast 1 1 1 2) && bAllNonneg (ctrlFast 1 1 1 3) && bAllNonneg (ctrlFast 1 1 1 4)) = true := by decide
lemma ok_c_11_u2 : (bAllNonneg (ctrlFast 1 1 2 2) && bAllNonneg (ctrlFast 1 1 2 3) && bAllNonneg (ctrlFast 1 1 2 4)) = true := by decide
lemma ok_c_11_u3 : (bAllNonneg (ctrlFast 1 1 3 3) && bAllNonneg (ctrlFast 1 1 3 4)) = true := by decide
lemma ok_c_11_u4 : (bAllNonneg (ctrlFast 1 1 4 4)) = true := by decide

lemma bIsZero_d5i_00 : ∀ j ∈ Finset.range 6, bIsZero (d5iFast 0 0 (Int.ofNat j)) = true := by
  have h := ok_d5i_00
  simp only [Bool.and_eq_true] at h
  intro j hj; rw [Finset.mem_range] at hj
  interval_cases j <;> simp_all

lemma bIsZero_d5j_00 : ∀ i ∈ Finset.range 5, bIsZero (d5jFast 0 0 (Int.ofNat i)) = true := by
  have h := ok_d5j_00
  simp only [Bool.and_eq_true] at h
  intro i hi; rw [Finset.mem_range] at hi
  interval_cases i <;> simp_all

lemma bIsZero_d5i_01 : ∀ j ∈ Finset.range 6, bIsZero (d5iFast 0 1 (Int.ofNat j)) = true := by
  have h := ok_d5i_01
  simp only [Bool.and_eq_true] at h
  intro j hj; rw [Finset.mem_range] at hj
  interval_cases j <;> simp_all

lemma bIsZero_d5j_01 : ∀ i ∈ Finset.range 5, bIsZero (d5jFast 0 1 (Int.ofNat i)) = true := by
  have h := ok_d5j_01
  simp only [Bool.and_eq_true] at h
  intro i hi; rw [Finset.mem_range] at hi
  interval_cases i <;> simp_all

lemma bIsZero_d5i_11 : ∀ j ∈ Finset.range 6, bIsZero (d5iFast 1 1 (Int.ofNat j)) = true := by
  have h := ok_d5i_11
  simp only [Bool.and_eq_true] at h
  intro j hj; rw [Finset.mem_range] at hj
  interval_cases j <;> simp_all

lemma bIsZero_d5j_11 : ∀ i ∈ Finset.range 5, bIsZero (d5jFast 1 1 (Int.ofNat i)) = true := by
  have h := ok_d5j_11
  simp only [Bool.and_eq_true] at h
  intro i hi; rw [Finset.mem_range] at hi
  interval_cases i <;> simp_all

lemma ctrl_nonneg_00 (n : ℕ) (hn : 4 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∀ u ∈ Finset.range 5, ∀ v ∈ Finset.range 5,
      0 ≤ applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 0 0)) := by
  have hx : 0 ≤ (n : ℝ) / 4 - 1 := by have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hy : 0 ≤ r - 1 := by linarith
  have hle : ∀ u v : ℕ, u < 5 → v < 5 → u ≤ v → bAllNonneg (ctrlFast 0 0 u v) = true := by
    have h0 := ok_c_00_u0; have h1 := ok_c_00_u1; have h2 := ok_c_00_u2
    have h3 := ok_c_00_u3; have h4 := ok_c_00_u4
    simp only [Bool.and_eq_true] at h0 h1 h2 h3 h4
    intro u v hu hv huv
    interval_cases u <;> interval_cases v <;> first | omega | simp_all
  intro u hu v hv
  rw [Finset.mem_range] at hu hv
  by_cases huv : u ≤ v
  · have hnn := evalB_nonneg_of_bAllNonneg _ (hle u v hu hv huv) ((n : ℝ) / 4 - 1) (r - 1) hx hy
    rw [evalB_ctrlFast] at hnn
    simpa using hnn
  · have hvu : v ≤ u := by omega
    have hnn := evalB_nonneg_of_bAllNonneg _ (hle v u hv hu hvu) ((n : ℝ) / 4 - 1) (r - 1) hx hy
    rw [evalB_ctrlFast] at hnn
    have hsym : applyTR u (n : ℝ) (fun j => applyTR v (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 0 0)) =
        applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 0 0)) := by
      rw [applyTR_comm]
      congr 1; funext j; congr 1; funext i
      exact polyDrift_barrierReal_symm n r i j 0 0
    simpa [hsym] using hnn

lemma ctrl_nonneg_01 (n : ℕ) (hn : 4 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∀ u ∈ Finset.range 5, ∀ v ∈ Finset.range 5,
      0 ≤ applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 0 1)) := by
  have hx : 0 ≤ (n : ℝ) / 4 - 1 := by have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hy : 0 ≤ r - 1 := by linarith
  have hall : ∀ u v : ℕ, u < 5 → v < 5 → bAllNonneg (ctrlFast 0 1 u v) = true := by
    have h0 := ok_c_01_u0; have h1 := ok_c_01_u1; have h2 := ok_c_01_u2
    have h3 := ok_c_01_u3; have h4 := ok_c_01_u4
    simp only [Bool.and_eq_true] at h0 h1 h2 h3 h4
    intro u v hu hv
    interval_cases u <;> interval_cases v <;> simp_all
  intro u hu v hv
  rw [Finset.mem_range] at hu hv
  have hnn := evalB_nonneg_of_bAllNonneg _ (hall u v hu hv) ((n : ℝ) / 4 - 1) (r - 1) hx hy
  rw [evalB_ctrlFast] at hnn
  simpa using hnn

lemma ctrl_nonneg_11 (n : ℕ) (hn : 4 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∀ u ∈ Finset.range 5, ∀ v ∈ Finset.range 5,
      0 ≤ applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 1 1)) := by
  have hx : 0 ≤ (n : ℝ) / 4 - 1 := by have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hy : 0 ≤ r - 1 := by linarith
  have hle : ∀ u v : ℕ, u < 5 → v < 5 → u ≤ v → bAllNonneg (ctrlFast 1 1 u v) = true := by
    have h0 := ok_c_11_u0; have h1 := ok_c_11_u1; have h2 := ok_c_11_u2
    have h3 := ok_c_11_u3; have h4 := ok_c_11_u4
    simp only [Bool.and_eq_true] at h0 h1 h2 h3 h4
    intro u v hu hv huv
    interval_cases u <;> interval_cases v <;> first | omega | simp_all
  intro u hu v hv
  rw [Finset.mem_range] at hu hv
  by_cases huv : u ≤ v
  · have hnn := evalB_nonneg_of_bAllNonneg _ (hle u v hu hv huv) ((n : ℝ) / 4 - 1) (r - 1) hx hy
    rw [evalB_ctrlFast] at hnn
    simpa using hnn
  · have hvu : v ≤ u := by omega
    have hnn := evalB_nonneg_of_bAllNonneg _ (hle v u hv hu hvu) ((n : ℝ) / 4 - 1) (r - 1) hx hy
    rw [evalB_ctrlFast] at hnn
    have hsym : applyTR u (n : ℝ) (fun j => applyTR v (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 1 1)) =
        applyTR v (n : ℝ) (fun j => applyTR u (n : ℝ) (fun i => polyDrift n r (barrierReal n r) i j 1 1)) := by
      rw [applyTR_comm]
      congr 1; funext j; congr 1; funext i
      exact polyDrift_barrierReal_symm n r i j 1 1
    simpa [hsym] using hnn

lemma suppressor_ge4 (n : ℕ) (hn : 4 ≤ n) (r : ℝ) (hr : 1 < r)
    (x : Finset (EllVertex n) → ℝ) (hx : IsFixationProb (ellGraph n) r x) :
    uniformFixProb x < wellMixedFixProb (2 * n + 2) r := by
  have hX : 0 ≤ (n : ℝ) / 4 - 1 := by have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hY : 0 < r - 1 := by linarith
  have hb0_eq : evalB b0Poly ((n : ℝ) / 4 - 1) (r - 1) = barrierReal n r 0 0 0 0 := by
    unfold b0Poly barrierReal; rw [evalB_sumH]
    apply Finset.sum_congr rfl; intro h _
    rw [evalB_bMulX, evalU_phiX]; simp
  have hbN_eq : evalB bNPoly ((n : ℝ) / 4 - 1) (r - 1) = barrierReal n r n n 1 1 := by
    unfold bNPoly barrierReal; rw [evalB_sumH]
    apply Finset.sum_congr rfl; intro h _
    rw [evalB_bMulX, evalU_phiFullX]
  have hbc_eq : evalB bcPoly ((n : ℝ) / 4 - 1) (r - 1) = barrierReal n r 1 0 0 0 := by
    unfold bcPoly barrierReal; rw [evalB_sumH]
    apply Finset.sum_congr rfl; intro h _
    rw [evalB_bMulX, evalU_phiX]; simp
  have hbt_eq : evalB btPoly ((n : ℝ) / 4 - 1) (r - 1) = barrierReal n r 0 0 1 0 := by
    unfold btPoly barrierReal; rw [evalB_sumH]
    apply Finset.sum_congr rfl; intro h _
    rw [evalB_bMulX, evalU_phiX]; simp
  apply suppression_of_barrier n (by omega) r hr x hx (barrierReal n r)
  · rw [← hb0_eq]; exact evalB_pos_of_bStrictAtX0 b0Poly ok_b0_pos _ _ hX hY
  · have hnn := evalB_nonneg_of_bAllNonneg _ ok_b0_ge_bN ((n : ℝ) / 4 - 1) (r - 1) hX (le_of_lt hY)
    rw [evalB_bSub, hb0_eq, hbN_eq] at hnn; linarith
  · exact barrierReal_symm n r 1 0 0 0
  · exact barrierReal_symm n r 0 0 1 0
  · have hpos := evalB_pos_of_bStrictAtX0 initGapPoly ok_initGap_pos ((n : ℝ) / 4 - 1) (r - 1) hX hY
    unfold initGapPoly at hpos
    rw [evalB_bSub, evalB_bAdd, evalB_bMulX, evalB_bMulX, hbc_eq, hbt_eq, hb0_eq] at hpos
    have h44 : evalU [4, 4] ((n : ℝ) / 4 - 1) = (n : ℝ) := by simp [evalU]; ring
    have h54 : evalU [5, 4] ((n : ℝ) / 4 - 1) = (n : ℝ) + 1 := by simp [evalU]; ring
    rw [h44, h54] at hpos; linarith
  · intro i j a b hi hj ha hb
    have h00 : ∀ i' j' : ℕ, i' ≤ n → j' ≤ n → 0 ≤ polyDrift n r (barrierReal n r) i' j' 0 0 :=
      bivariate_hypergeom_nonneg n hn (fun i' j' => polyDrift n r (barrierReal n r) i' j' 0 0)
        (fun j' => isDegLe5_polyDrift_i n r j' 0 0)
        (fun i' => isDegLe5_polyDrift_j n r i' 0 0)
        (fun j' hj' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5i_00 j' hj') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5iFast] at hz; simpa using hz)
        (fun i' hi' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5j_00 i' hi') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5jFast] at hz; simpa using hz)
        (ctrl_nonneg_00 n hn r hr)
    have h01 : ∀ i' j' : ℕ, i' ≤ n → j' ≤ n → 0 ≤ polyDrift n r (barrierReal n r) i' j' 0 1 :=
      bivariate_hypergeom_nonneg n hn (fun i' j' => polyDrift n r (barrierReal n r) i' j' 0 1)
        (fun j' => isDegLe5_polyDrift_i n r j' 0 1)
        (fun i' => isDegLe5_polyDrift_j n r i' 0 1)
        (fun j' hj' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5i_01 j' hj') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5iFast] at hz; simpa using hz)
        (fun i' hi' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5j_01 i' hi') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5jFast] at hz; simpa using hz)
        (ctrl_nonneg_01 n hn r hr)
    have h11 : ∀ i' j' : ℕ, i' ≤ n → j' ≤ n → 0 ≤ polyDrift n r (barrierReal n r) i' j' 1 1 :=
      bivariate_hypergeom_nonneg n hn (fun i' j' => polyDrift n r (barrierReal n r) i' j' 1 1)
        (fun j' => isDegLe5_polyDrift_i n r j' 1 1)
        (fun i' => isDegLe5_polyDrift_j n r i' 1 1)
        (fun j' hj' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5i_11 j' hj') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5iFast] at hz; simpa using hz)
        (fun i' hi' => by
          have hz := evalB_eq_zero_of_bIsZero _ (bIsZero_d5j_11 i' hi') ((n : ℝ) / 4 - 1) (r - 1)
          rw [evalB_d5jFast] at hz; simpa using hz)
        (ctrl_nonneg_11 n hn r hr)
    interval_cases a <;> interval_cases b
    · simpa using h00 i j hi hj
    · simpa using h01 i j hi hj
    · rw [← polyDrift_barrierReal_symm]; simpa using h01 j i hj hi
    · simpa using h11 i j hi hj

/-! ### Section 11: Main all-orders theorem -/

/-- Every ℓ-graph `ℓ_{2n+2}` (`n ≥ 2`) is a suppressor of selection for the Birth–death
Moran process for every mutant fitness `r > 1`. -/
theorem proof :
    ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 1 < r →
      (∃! x : Finset (EllVertex n) → ℝ, IsFixationProb (ellGraph n) r x) ∧
      ∀ x : Finset (EllVertex n) → ℝ, IsFixationProb (ellGraph n) r x →
        uniformFixProb x < wellMixedFixProb (2 * n + 2) r := by
  intro n hn r hr
  refine ⟨existsUnique_isFixationProb n (by omega) r (by linarith), fun x hx => ?_⟩
  by_cases h2 : n = 2
  · subst h2; exact suppressor_n2 r hr x hx
  · by_cases h3 : n = 3
    · subst h3; exact suppressor_n3 r hr x hx
    · exact suppressor_ge4 n (by omega) r hr x hx

end Bio.ell_graph_suppressors_moran_bd
