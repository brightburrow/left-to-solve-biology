import Mathlib
import Statements.«nimfa-sis-decay-complete-graph-bound»

/-!
Complete zero-`sorry` Lean 4 proof of `nimfa-sis-decay-complete-graph-bound`:
Persoons–Sensi–Prasse–Van Mieghem Conjecture 1 (Phys. Rev. E 109, 034308, 2024):
for every finite simple graph with symmetric adjacency matrix `A`, every sub-threshold
infection rate `τ ≥ 0` satisfying the Rayleigh-quotient bound `τ · (xᵀ A x) ≤ xᵀ x`,
and every solution `v` of the NIMFA SIS ODE from the all-infected state `v(0) = 1`,
the mean prevalence satisfies `y(t) = (1/n) ∑_i v_i(t) ≤ 1 / (1 + t)` for all `t ≥ 0`.

Proof overview:
1. Box invariance: for all `t > 0` and all `i`, `0 < v_i(t) < 1` (upper bound from
   `v_i(t) = 1 ⇒ v_i'(t) = -1 < 0`; lower bound from monotonicity of `t ↦ exp(t) * v_i(t)`
   up to any putative first zero).
2. Potential `g(x) = -log(1 - x) - x` and dissipation function `φ(x) = x^3 / (1 - x)` on `[0, 1)`,
   satisfying two elementary 1D tangent-line convexity inequalities:
   - `g(x) - g(h) ≥ (h / (1 - h)) * (x - h)`
   - `φ(x) - φ(h) ≥ (h * (3 - 2 * h) / (1 - h)) * (g(x) - g(h))`
3. Along the NIMFA trajectory, `G(t) = (1/n) ∑_i g(v_i(t))` satisfies
   `G'(t) = (τ · vᵀ A v - ‖v‖²)/n - (1/n) ∑_i φ(v_i(t)) ≤ -(1/n) ∑_i φ(v_i(t))`.
4. With `h(t) = 1 / (1 + t)`, `E(t) = G(t) - g(h(t))`, and the explicit polynomial
   integrating factor `W(t) = t * (1 + t)^2 * E(t)`, we have `W'(t) ≤ 0` for all `t > 0`
   and `W(t) → 0` as `t → 0⁺` (using `Real.continuous_mul_log` and `v_i'(0) = -1`).
5. Hence `W(t) ≤ 0`, so `E(t) ≤ 0`, and averaging the first tangent-line bound at
   `h(t) = 1 / (1 + t)` yields `y(t) ≤ 1 / (1 + t)`.

Note on related literature: an unreviewed Zenodo preprint posted November 1, 2026
(doi:10.5281/zenodo.23856194; concept DOI 10.5281/zenodo.23856193) also addresses these
conjectures on paper via Volterra-type Lyapunov functions and Jensen's inequality.
This file provides a self-contained, kernel-checked Lean 4 formalization of the
full-graph theorem on `Set.Ici 0` (fixing the negative-time blowup vacuity of PR #76's
`∀ t : ℝ, HasDerivAt` quantifier while retaining PR #76's Rayleigh-quotient structure).

Written by @brightburrow.
Builds-on: #76.
-/

namespace Bio.nimfa_sis_decay_complete_graph_bound

/-! ### Section 1: Potential `gFun`, dissipation `phiFun`, and tangent-line inequalities -/

private noncomputable def gFun (x : ℝ) : ℝ :=
  -Real.log (1 - x) - x

private noncomputable def phiFun (x : ℝ) : ℝ :=
  x ^ 3 / (1 - x)

private lemma hasDerivAt_gFun {x : ℝ} (hx : x < 1) :
    HasDerivAt gFun (x / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - x)) x :=
    hsub.log h1x
  have hcomb : HasDerivAt gFun (-(-1 / (1 - x)) - 1) x := hlog.fun_neg.fun_sub (hasDerivAt_id x)
  refine hcomb.congr_deriv ?_
  field_simp [h1x]
  ring

private lemma hasDerivAt_phiFun {x : ℝ} (hx : x < 1) :
    HasDerivAt phiFun (x ^ 2 * (3 - 2 * x) / (1 - x) ^ 2) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have hnum : HasDerivAt (fun s : ℝ => s ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hdiv : HasDerivAt phiFun ((3 * x ^ 2 * (1 - x) - x ^ 3 * (-1)) / (1 - x) ^ 2) x :=
    hnum.fun_div hden h1x
  refine hdiv.congr_deriv ?_
  field_simp [h1x]
  ring

private lemma gFun_tangent_bound {x h : ℝ} (hx : x < 1) (hh : h < 1) :
    (h / (1 - h)) * (x - h) ≤ gFun x - gFun h := by
  let D : ℝ → ℝ := fun s => gFun s - gFun h - (h / (1 - h)) * (s - h)
  have hD_deriv : ∀ s : ℝ, s < 1 →
      HasDerivAt D ((s - h) / ((1 - s) * (1 - h))) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith
    have h1h : 1 - h ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => gFun t - gFun h) (s / (1 - s)) s :=
      (hasDerivAt_gFun hs).sub_const (gFun h)
    have hd2 : HasDerivAt (fun t => (h / (1 - h)) * (t - h)) (h / (1 - h)) s := by
      simpa using ((hasDerivAt_id s).sub_const h).const_mul (h / (1 - h))
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [h1s, h1h]
    ring
  have hDh : D h = 0 := by simp [D]
  suffices h0 : 0 ≤ D x by
    simp only [D] at h0
    linarith
  rcases le_total h x with hle | hle
  · have hmono : MonotoneOn D (Set.Icc h x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h x) ?_ ?_ ?_
      · intro s hs
        exact (hD_deriv s (lt_of_le_of_lt hs.2 hx)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hD_deriv s (lt_trans hs.2 hx)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hD_deriv s (lt_trans hs.2 hx)).deriv]
        have hs1 : 0 < 1 - s := by linarith [hs.2]
        have hh1 : 0 < 1 - h := by linarith
        exact div_nonneg (by linarith [hs.1]) (mul_pos hs1 hh1).le
    rw [← hDh]
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hanti : AntitoneOn D (Set.Icc x h) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x h) ?_ ?_ ?_
      · intro s hs
        exact (hD_deriv s (lt_of_le_of_lt hs.2 hh)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hD_deriv s (lt_trans hs.2 hh)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hD_deriv s (lt_trans hs.2 hh)).deriv]
        have hs1 : 0 < 1 - s := by linarith [hs.2]
        have hh1 : 0 < 1 - h := by linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (mul_pos hs1 hh1).le
    rw [← hDh]
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

private lemma slope_phi_mono {a b : ℝ} (ha : a < 1) (hb : b < 1) (hab : a ≤ b) :
    a * (3 - 2 * a) / (1 - a) ≤ b * (3 - 2 * b) / (1 - b) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ h1a h1b]
  have hdiff : b * (3 - 2 * b) * (1 - a) - a * (3 - 2 * a) * (1 - b) =
      (b - a) * (2 * (a - 1) * (b - 1) + 1) := by ring
  have hpos : 0 < 2 * (a - 1) * (b - 1) + 1 := by nlinarith
  nlinarith

private lemma phiFun_tangent_bound {x h : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hh0 : 0 ≤ h) (hh1 : h < 1) :
    (h * (3 - 2 * h) / (1 - h)) * (gFun x - gFun h) ≤ phiFun x - phiFun h := by
  let m : ℝ := h * (3 - 2 * h) / (1 - h)
  let D : ℝ → ℝ := fun s => phiFun s - phiFun h - m * (gFun s - gFun h)
  have hD_deriv : ∀ s : ℝ, s < 1 →
      HasDerivAt D ((s / (1 - s)) * (s * (3 - 2 * s) / (1 - s) - m)) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => phiFun t - phiFun h)
        (s ^ 2 * (3 - 2 * s) / (1 - s) ^ 2) s :=
      (hasDerivAt_phiFun hs).sub_const (phiFun h)
    have hd2 : HasDerivAt (fun t => m * (gFun t - gFun h)) (m * (s / (1 - s))) s :=
      ((hasDerivAt_gFun hs).sub_const (gFun h)).const_mul m
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [h1s]
  have hDh : D h = 0 := by simp [D]
  suffices h0 : 0 ≤ D x by
    simp only [D, m] at h0
    linarith
  rcases le_total h x with hle | hle
  · have hmono : MonotoneOn D (Set.Icc h x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h x) ?_ ?_ ?_
      · intro s hs
        exact (hD_deriv s (lt_of_le_of_lt hs.2 hx1)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hD_deriv s (lt_trans hs.2 hx1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hD_deriv s (lt_trans hs.2 hx1)).deriv]
        have hs0 : 0 ≤ s := le_trans hh0 (le_of_lt hs.1)
        have hs1 : s < 1 := lt_trans hs.2 hx1
        have hq : m ≤ s * (3 - 2 * s) / (1 - s) :=
          slope_phi_mono hh1 hs1 (le_of_lt hs.1)
        exact mul_nonneg (div_nonneg hs0 (by linarith)) (by linarith)
    rw [← hDh]
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hanti : AntitoneOn D (Set.Icc x h) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x h) ?_ ?_ ?_
      · intro s hs
        exact (hD_deriv s (lt_of_le_of_lt hs.2 hh1)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hD_deriv s (lt_trans hs.2 hh1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hD_deriv s (lt_trans hs.2 hh1)).deriv]
        have hs0 : 0 ≤ s := le_trans hx0 (le_of_lt hs.1)
        have hs1 : s < 1 := lt_trans hs.2 hh1
        have hq : s * (3 - 2 * s) / (1 - s) ≤ m :=
          slope_phi_mono hs1 hh1 (le_of_lt hs.2)
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs0 (by linarith)) (by linarith)
    rw [← hDh]
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-! ### Section 2: Box invariance `0 < v_i(t) < 1` for all `t > 0` -/

private lemma scalar_lt_one_of_ode {w c : ℝ → ℝ}
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt w (-(w t) + (1 - w t) * c t) (Set.Ici 0) t)
    (hw0 : w 0 = 1) :
    ∀ t : ℝ, 0 < t → w t < 1 := by
  have hcontOn : ContinuousOn w (Set.Ici 0) := fun t ht => (hode t ht).continuousWithinAt
  intro t₁ ht₁
  by_contra hge
  push Not at hge
  have hd0 : HasDerivWithinAt w (-1) (Set.Ici 0) 0 := by
    simpa [hw0] using hode 0 le_rfl
  have hslope0 : Filter.Tendsto (fun s : ℝ => (w s - w 0) / (s - 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have h1 : Filter.Tendsto (slope w 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono 0 (fun s (hs : 0 < s) => ⟨le_of_lt hs, ne_of_gt hs⟩))
    refine h1.congr (fun s => ?_)
    simp [slope_def_field]
  have hev0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (w s - w 0) / (s - 0) < 0 :=
    hslope0.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hIoo_mem : Set.Ioo (0 : ℝ) t₁ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT ht₁
  obtain ⟨δ, hδ_neg, hδ_Ioo⟩ := (hev0.and hIoo_mem).exists
  have hwδ : w δ < 1 := by
    have hpos : 0 < δ - 0 := by linarith [hδ_Ioo.1]
    have hmul : w δ - w 0 < 0 := by
      rcases div_neg_iff.mp hδ_neg with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    linarith [hw0]
  let S : Set ℝ := {s ∈ Set.Icc δ t₁ | 1 ≤ w s}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨le_of_lt hδ_Ioo.2, le_rfl⟩, hge⟩
  have hS_closed : IsClosed S := by
    have hcontIcc : ContinuousOn w (Set.Icc δ t₁) :=
      hcontOn.mono (fun s hs => le_trans (le_of_lt hδ_Ioo.1) hs.1)
    exact hcontIcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨δ, fun s hs => hs.1.1⟩
  let s₀ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hδ_lt : δ < s₀ := by
    rcases lt_or_eq_of_le hs₀_mem.1.1 with h | h
    · exact h
    · exfalso
      have : 1 ≤ w δ := h ▸ hs₀_mem.2
      linarith
  have hs₀_pos : 0 < s₀ := lt_trans hδ_Ioo.1 hδ_lt
  have hlt_before : ∀ s : ℝ, δ ≤ s → s < s₀ → w s < 1 := by
    intro s hsδ hss₀
    by_contra h1
    push Not at h1
    have hsS : s ∈ S := ⟨⟨hsδ, le_trans (le_of_lt hss₀) hs₀_mem.1.2⟩, h1⟩
    exact absurd (csInf_le hS_bdd hsS) (not_le_of_gt hss₀)
  have hws₀ : w s₀ = 1 := by
    apply le_antisymm _ hs₀_mem.2
    have hcont_s₀ : ContinuousAt w s₀ :=
      ((hode s₀ (le_of_lt hs₀_pos)).hasDerivAt (Ici_mem_nhds hs₀_pos)).continuousAt
    have htend : Filter.Tendsto w (nhdsWithin s₀ (Set.Iio s₀)) (nhds (w s₀)) :=
      hcont_s₀.tendsto.mono_left nhdsWithin_le_nhds
    have hev_le : ∀ᶠ s in nhdsWithin s₀ (Set.Iio s₀), w s ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT hδ_lt] with s hs
      exact le_of_lt (hlt_before s (le_of_lt hs.1) hs.2)
    exact le_of_tendsto htend hev_le
  have hds₀ : HasDerivAt w (-1) s₀ := by
    simpa [hws₀] using (hode s₀ (le_of_lt hs₀_pos)).hasDerivAt (Ici_mem_nhds hs₀_pos)
  have hslopes₀ : Filter.Tendsto (fun s : ℝ => (w s - w s₀) / (s - s₀))
      (nhdsWithin s₀ (Set.Iio s₀)) (nhds (-1)) := by
    have h1 : Filter.Tendsto (slope w s₀) (nhdsWithin s₀ (Set.Iio s₀)) (nhds (-1)) :=
      (hasDerivAt_iff_tendsto_slope.mp hds₀).mono_left
        (nhdsWithin_mono s₀ (fun s (hs : s < s₀) => ne_of_lt hs))
    refine h1.congr (fun s => ?_)
    simp [slope_def_field]
  have hevs₀ : ∀ᶠ s in nhdsWithin s₀ (Set.Iio s₀), (w s - w s₀) / (s - s₀) < 0 :=
    hslopes₀.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨s, hs_neg, hs_Ioo⟩ := (hevs₀.and (Ioo_mem_nhdsLT hδ_lt)).exists
  have hnum_neg : w s - w s₀ < 0 := by
    rw [hws₀]
    linarith [hlt_before s (le_of_lt hs_Ioo.1) hs_Ioo.2]
  have hden_neg : s - s₀ < 0 := by linarith [hs_Ioo.2]
  have hquot_pos : 0 < (w s - w s₀) / (s - s₀) := div_pos_of_neg_of_neg hnum_neg hden_neg
  linarith

private lemma nimfa_box {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hAnonneg : ∀ i j, 0 ≤ A i j) (τ : ℝ) (hτ : 0 ≤ τ)
    (v : ℝ → Fin n → ℝ)
    (hode : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => v s i)
      (-(v t i) + τ * (1 - v t i) * ∑ j, A i j * v t j) (Set.Ici 0) t)
    (hv0 : ∀ i, v 0 i = 1) :
    ∀ t : ℝ, 0 < t → ∀ i : Fin n, 0 < v t i ∧ v t i < 1 := by
  have hlt1 : ∀ t : ℝ, 0 < t → ∀ i : Fin n, v t i < 1 := by
    intro t ht i
    have hode_i : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r => v r i)
        (-(v s i) + (1 - v s i) * (τ * ∑ j, A i j * v s j)) (Set.Ici 0) s := by
      intro s hs
      refine (hode s hs i).congr_deriv ?_
      ring
    exact scalar_lt_one_of_ode hode_i (hv0 i) t ht
  have hle1 : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, v t i ≤ 1 := by
    intro t ht i
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hv0 i]
    · exact le_of_lt (hlt1 t hpos i)
  have hcontOn : ∀ i : Fin n, ContinuousOn (fun s => v s i) (Set.Ici 0) := fun i s hs =>
    (hode s hs i).continuousWithinAt
  have hpos_all : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, 0 < v t i := by
    intro t₁ ht₁
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | ∃ i : Fin n, v s i ≤ 0}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hnot⟩
    have hS_closed : IsClosed S := by
      have hEq : S = ⋃ i : Fin n, (Set.Icc 0 t₁ ∩ (fun s => v s i) ⁻¹' Set.Iic 0) := by
        ext s
        simp [S]
      rw [hEq]
      refine isClosed_iUnion_of_finite (fun i => ?_)
      have hci : ContinuousOn (fun s => v s i) (Set.Icc 0 t₁) :=
        (hcontOn i).mono (fun s hs => hs.1)
      exact hci.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    let s₀ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    obtain ⟨i₀, hi₀⟩ := hs₀_mem.2
    have hs₀_pos : 0 < s₀ := by
      rcases lt_or_eq_of_le hs₀_mem.1.1 with h | h
      · exact h
      · exfalso
        have : v 0 i₀ ≤ 0 := h.symm ▸ hi₀
        linarith [hv0 i₀]
    have hnonneg_on : ∀ s ∈ Set.Icc 0 s₀, ∀ j : Fin n, 0 ≤ v s j := by
      intro s hs j
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · by_contra hneg
        push Not at hneg
        have hsS : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hlt) hs₀_mem.1.2⟩, j, le_of_lt hneg⟩
        exact absurd (csInf_le hS_bdd hsS) (not_le_of_gt hlt)
      · have hcont_j : ContinuousAt (fun r => v r j) s₀ :=
          ((hode s₀ (le_of_lt hs₀_pos) j).hasDerivAt (Ici_mem_nhds hs₀_pos)).continuousAt
        have htend : Filter.Tendsto (fun r => v r j) (nhdsWithin s₀ (Set.Iio s₀)) (nhds (v s₀ j)) :=
          hcont_j.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ r in nhdsWithin s₀ (Set.Iio s₀), 0 ≤ v r j := by
          filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with r hr
          by_contra hneg
          push Not at hneg
          have hrS : r ∈ S := ⟨⟨le_of_lt hr.1, le_trans (le_of_lt hr.2) hs₀_mem.1.2⟩, j, le_of_lt hneg⟩
          exact absurd (csInf_le hS_bdd hrS) (not_le_of_gt hr.2)
        exact ge_of_tendsto htend hev
    let q : ℝ → ℝ := fun s => Real.exp s * v s i₀
    have hq_deriv : ∀ s : ℝ, 0 < s → HasDerivAt q
        (Real.exp s * (τ * (1 - v s i₀) * ∑ j, A i₀ j * v s j)) s := by
      intro s hs
      have h1 := (Real.hasDerivAt_exp s).fun_mul ((hode s (le_of_lt hs) i₀).hasDerivAt (Ici_mem_nhds hs))
      refine h1.congr_deriv ?_
      ring
    have hq_cont : ContinuousOn q (Set.Icc 0 s₀) :=
      Real.continuous_exp.continuousOn.mul ((hcontOn i₀).mono (fun s hs => hs.1))
    have hq_mono : MonotoneOn q (Set.Icc 0 s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₀) hq_cont ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hq_deriv s hs.1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hq_deriv s hs.1).deriv]
        have hs_mem : s ∈ Set.Icc 0 s₀ := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        have hsum_nn : 0 ≤ ∑ j, A i₀ j * v s j :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (hAnonneg i₀ j) (hnonneg_on s hs_mem j))
        have h1v : 0 ≤ 1 - v s i₀ := by linarith [hle1 s (le_of_lt hs.1) i₀]
        exact mul_nonneg (Real.exp_pos s).le (mul_nonneg (mul_nonneg hτ h1v) hsum_nn)
    have hq0_le : q 0 ≤ q s₀ := hq_mono ⟨le_rfl, le_of_lt hs₀_pos⟩ ⟨le_of_lt hs₀_pos, le_rfl⟩ (le_of_lt hs₀_pos)
    have hq0 : q 0 = 1 := by simp [q, hv0 i₀]
    have hqs₀ : q s₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s₀).le hi₀
    linarith
  intro t ht i
  exact ⟨hpos_all t (le_of_lt ht) i, hlt1 t ht i⟩

/-! ### Section 3: Main theorem via integrating factor `W(t) = t * (1 + t)^2 * E(t)` -/

theorem proof :
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∀ i, A i i = 0) → (∀ i j, A i j = 0 ∨ A i j = 1) →
      ∀ τ : ℝ, 0 ≤ τ → (∀ x : Fin n → ℝ, τ * (∑ i, x i * ∑ j, A i j * x j) ≤ ∑ i, x i * x i) →
      ∀ v : ℝ → Fin n → ℝ,
        (∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => v s i)
          (-(v t i) + τ * (1 - v t i) * ∑ j, A i j * v t j) (Set.Ici 0) t) →
        (∀ i, v 0 i = 1) →
        ∀ t : ℝ, 0 ≤ t → (∑ i, v t i) / n ≤ 1 / (1 + t) := by
  intro n hn A _ _ hA01 τ hτ hRay v hode hv0 t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hv0, hn_ne]
  have hAnonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    rcases hA01 i j with h | h <;> linarith
  have hbox := nimfa_box A hAnonneg τ hτ v hode hv0
  let G : ℝ → ℝ := fun s => (∑ i : Fin n, gFun (v s i)) / (n : ℝ)
  let hRef : ℝ → ℝ := fun s => 1 / (1 + s)
  let E : ℝ → ℝ := fun s => G s - gFun (hRef s)
  let W : ℝ → ℝ := fun s => s * (1 + s) ^ 2 * E s
  have hG_deriv : ∀ s : ℝ, 0 < s →
      HasDerivAt G
        ((∑ i : Fin n, (τ * (v s i * ∑ j, A i j * v s j) - v s i * v s i - phiFun (v s i))) / (n : ℝ)) s := by
    intro s hs
    have hterm : ∀ i : Fin n, HasDerivAt (fun r => gFun (v r i))
        (τ * (v s i * ∑ j, A i j * v s j) - v s i * v s i - phiFun (v s i)) s := by
      intro i
      have hlt1 : v s i < 1 := (hbox s hs i).2
      have h1v : 1 - v s i ≠ 0 := by linarith
      have hc := (hasDerivAt_gFun hlt1).comp s ((hode s (le_of_lt hs) i).hasDerivAt (Ici_mem_nhds hs))
      refine hc.congr_deriv ?_
      unfold phiFun
      field_simp [h1v]
      ring
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun i _ => hterm i)
    simpa [G] using hsum.div_const (n : ℝ)
  have hgRef_deriv : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r => gFun (hRef r)) (-phiFun (hRef s)) s := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hh_lt : hRef s < 1 := by
      unfold hRef
      rw [div_lt_one (by linarith : (0 : ℝ) < 1 + s)]
      linarith
    have hh_deriv : HasDerivAt hRef (-1 / (1 + s) ^ 2) s := by
      have hd := (hasDerivAt_const s (1 : ℝ)).fun_div
        ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)) h1s
      refine hd.congr_deriv ?_
      ring
    have hc := (hasDerivAt_gFun hh_lt).comp s hh_deriv
    refine hc.congr_deriv ?_
    unfold hRef phiFun
    field_simp [h1s, hs_ne]
  have hW_deriv : ∀ s : ℝ, 0 < s → ∃ dW : ℝ, HasDerivAt W dW s ∧ dW ≤ 0 := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hE_deriv := (hG_deriv s hs).fun_sub (hgRef_deriv s hs)
    have hpoly_deriv : HasDerivAt (fun r : ℝ => r * (1 + r) ^ 2) ((3 * s + 1) * (1 + s)) s := by
      have h1 : HasDerivAt (fun r : ℝ => (1 + r) ^ 2) (2 * (1 + s)) s := by
        have hd := ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)).fun_pow 2
        refine hd.congr_deriv ?_
        ring
      have h2 := (hasDerivAt_id' s).fun_mul h1
      refine h2.congr_deriv ?_
      ring
    refine ⟨(3 * s + 1) * (1 + s) * E s +
        s * (1 + s) ^ 2 *
          ((∑ i : Fin n, (τ * (v s i * ∑ j, A i j * v s j) - v s i * v s i - phiFun (v s i))) / (n : ℝ) -
            (-phiFun (hRef s))), hpoly_deriv.fun_mul hE_deriv, ?_⟩
    have hsum_split :
        ∑ i : Fin n, (τ * (v s i * ∑ j, A i j * v s j) - v s i * v s i - phiFun (v s i)) =
          (τ * ∑ i : Fin n, v s i * ∑ j, A i j * v s j) - (∑ i : Fin n, v s i * v s i) -
            ∑ i : Fin n, phiFun (v s i) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    have hRay_s : τ * ∑ i : Fin n, v s i * ∑ j, A i j * v s j ≤ ∑ i : Fin n, v s i * v s i :=
      hRay (v s)
    have hEd_le :
        (∑ i : Fin n, (τ * (v s i * ∑ j, A i j * v s j) - v s i * v s i - phiFun (v s i))) / (n : ℝ) -
            (-phiFun (hRef s)) ≤
          -((∑ i : Fin n, phiFun (v s i)) / (n : ℝ) - phiFun (hRef s)) := by
      rw [hsum_split]
      have h1 : ((τ * ∑ i, v s i * ∑ j, A i j * v s j) - (∑ i, v s i * v s i) -
          ∑ i, phiFun (v s i)) / (n : ℝ) ≤ (-(∑ i, phiFun (v s i))) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        linarith
      linarith [neg_div (n : ℝ) (∑ i : Fin n, phiFun (v s i))]
    have hh0 : 0 ≤ hRef s := div_nonneg (by norm_num) (by linarith)
    have hh1 : hRef s < 1 := by
      unfold hRef
      rw [div_lt_one (by linarith : (0 : ℝ) < 1 + s)]
      linarith
    have htan_sum :
        (hRef s * (3 - 2 * hRef s) / (1 - hRef s)) *
            (∑ i : Fin n, (gFun (v s i) - gFun (hRef s))) ≤
          ∑ i : Fin n, (phiFun (v s i) - phiFun (hRef s)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ =>
        phiFun_tangent_bound (le_of_lt (hbox s hs i).1) (hbox s hs i).2 hh0 hh1)
    have havg_tan :
        (hRef s * (3 - 2 * hRef s) / (1 - hRef s)) * E s ≤
          (∑ i : Fin n, phiFun (v s i)) / (n : ℝ) - phiFun (hRef s) := by
      have h1 : (∑ i : Fin n, (gFun (v s i) - gFun (hRef s))) / (n : ℝ) = E s := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_ne, E, G]
      have h2 : (∑ i : Fin n, (phiFun (v s i) - phiFun (hRef s))) / (n : ℝ) =
          (∑ i : Fin n, phiFun (v s i)) / (n : ℝ) - phiFun (hRef s) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_ne]
      rw [← h1, ← h2, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right htan_sum hn_pos.le
    have hcoeff_eq : hRef s * (3 - 2 * hRef s) / (1 - hRef s) = (3 * s + 1) / (s * (1 + s)) := by
      unfold hRef
      field_simp [h1s, hs_ne]
      ring
    rw [hcoeff_eq] at havg_tan
    have hfac_pos : 0 < s * (1 + s) ^ 2 := mul_pos hs (sq_pos_of_pos (by linarith))
    have hcomb :
        (3 * s + 1) * (1 + s) * E s +
          s * (1 + s) ^ 2 * (-((∑ i : Fin n, phiFun (v s i)) / (n : ℝ) - phiFun (hRef s))) ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left havg_tan hfac_pos.le
      have hident : s * (1 + s) ^ 2 * ((3 * s + 1) / (s * (1 + s)) * E s) =
          (3 * s + 1) * (1 + s) * E s := by
        field_simp [h1s, hs_ne]
      linarith
    nlinarith
  have hW_anti : AntitoneOn W (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hd, _⟩ := hW_deriv s hs
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      obtain ⟨_, hd, _⟩ := hW_deriv s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      obtain ⟨dW, hd, hle⟩ := hW_deriv s hs
      rwa [hd.deriv]
  have hW_lim : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hterm_lim : ∀ i : Fin n,
        Filter.Tendsto (fun s : ℝ => s * gFun (v s i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro i
      have hd0 : HasDerivWithinAt (fun s => v s i) (-1) (Set.Ici 0) 0 := by
        simpa [hv0 i] using hode 0 le_rfl i
      have hslope : Filter.Tendsto (fun s : ℝ => (1 - v s i) / s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : Filter.Tendsto (slope (fun s => v s i) 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
            (nhdsWithin_mono 0 (fun s (hs : 0 < s) => ⟨le_of_lt hs, ne_of_gt hs⟩))
        have h2 : Filter.Tendsto (fun s => -slope (fun r => v r i) 0 s)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa using h1.neg
        refine h2.congr (fun s => ?_)
        simp only [slope_def_field, hv0 i, sub_zero]
        ring
      have hinv : Filter.Tendsto (fun s : ℝ => s / (1 - v s i))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := hslope.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        simpa [inv_div] using this
      have hcont0 : ContinuousWithinAt (fun s => v s i) (Set.Ici 0) 0 :=
        (hode 0 le_rfl i).continuousWithinAt
      have hml : Filter.Tendsto (fun s : ℝ => (1 - v s i) * Real.log (1 - v s i))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousWithinAt (fun s : ℝ => (1 - v s i) * Real.log (1 - v s i))
            (Set.Ici 0) 0 :=
          (Real.continuous_mul_log.continuousAt).comp_continuousWithinAt
            (continuousWithinAt_const.sub hcont0)
        have ht0 := hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        simpa [hv0 i] using ht0
      have hlog_part : Filter.Tendsto (fun s : ℝ => -(s * Real.log (1 - v s i)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hprod : Filter.Tendsto
            (fun s : ℝ => -((s / (1 - v s i)) * ((1 - v s i) * Real.log (1 - v s i))))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 * 0))) := (hinv.mul hml).neg
        rw [mul_zero, neg_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have h1v : 1 - v s i ≠ 0 := by linarith [(hbox s hs i).2]
        field_simp [h1v]
      have hlin_part : Filter.Tendsto (fun s : ℝ => s * v s i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : ContinuousWithinAt (fun s : ℝ => s * v s i) (Set.Ici 0) 0 :=
          continuousWithinAt_id.mul hcont0
        have ht0 := h1.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        simpa using ht0
      have hsub := hlog_part.sub hlin_part
      rw [sub_zero] at hsub
      refine hsub.congr (fun s => ?_)
      unfold gFun
      ring
    have hgRef_lim : Filter.Tendsto (fun s : ℝ => s * gFun (hRef s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hml_s : Filter.Tendsto (fun s : ℝ => s * Real.log s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ht0 := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht0
      have hlog1s : Filter.Tendsto (fun s : ℝ => s * Real.log (1 + s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : ContinuousAt (fun s : ℝ => s * Real.log (1 + s)) 0 :=
          continuousAt_id.mul ((continuousAt_const.add continuousAt_id).log (by norm_num))
        have ht0 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht0
      have hlin : Filter.Tendsto (fun s : ℝ => s / (1 + s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : ContinuousAt (fun s : ℝ => s / (1 + s)) 0 :=
          continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
        have ht0 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht0
      have hcomb := (hml_s.neg.add hlog1s).sub hlin
      simp only [neg_zero, add_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      have h1s_pos : 0 < 1 + s := by linarith
      have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
      have hsub_eq : 1 - hRef s = s / (1 + s) := by
        unfold hRef
        field_simp [h1s_ne]
        ring
      unfold gFun
      rw [hsub_eq, Real.log_div (ne_of_gt hs0) h1s_ne]
      unfold hRef
      ring
    have hsum_lim : Filter.Tendsto (fun s : ℝ => (∑ i : Fin n, s * gFun (v s i)) / (n : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hterm_lim i)
      simp only [Finset.sum_const_zero] at h1
      simpa using h1.div_const (n : ℝ)
    have hsq_lim : Filter.Tendsto (fun s : ℝ => (1 + s) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : ContinuousAt (fun s : ℝ => (1 + s) ^ 2) 0 :=
        ((continuousAt_const.add continuousAt_id).pow 2)
      have ht0 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht0
    have hfull := hsq_lim.mul (hsum_lim.sub hgRef_lim)
    simp only [sub_zero, mul_zero] at hfull
    refine hfull.congr (fun s => ?_)
    simp only [W, E, G, ← Finset.mul_sum]
    ring
  have hWt_le : W t ≤ 0 := by
    have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), W t ≤ W s := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
      exact hW_anti hs.1 ht_pos (le_of_lt hs.2)
    exact ge_of_tendsto hW_lim hev
  have hEt_le : E t ≤ 0 := by
    have hfac : 0 < t * (1 + t) ^ 2 := mul_pos ht_pos (sq_pos_of_pos (by linarith))
    nlinarith [show W t = t * (1 + t) ^ 2 * E t from rfl]
  have hh_lt : hRef t < 1 := by
    unfold hRef
    rw [div_lt_one (by linarith : (0 : ℝ) < 1 + t)]
    linarith
  have htan1 :
      (hRef t / (1 - hRef t)) * (∑ i : Fin n, (v t i - hRef t)) ≤
        ∑ i : Fin n, (gFun (v t i) - gFun (hRef t)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => gFun_tangent_bound (hbox t ht_pos i).2 hh_lt)
  have havg1 : (hRef t / (1 - hRef t)) * ((∑ i : Fin n, v t i) / (n : ℝ) - hRef t) ≤ E t := by
    have h1 : (∑ i : Fin n, (v t i - hRef t)) / (n : ℝ) = (∑ i : Fin n, v t i) / (n : ℝ) - hRef t := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_ne]
    have h2 : (∑ i : Fin n, (gFun (v t i) - gFun (hRef t))) / (n : ℝ) = E t := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_ne, E, G]
    rw [← h1, ← h2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right htan1 hn_pos.le
  have hratio_pos : 0 < hRef t / (1 - hRef t) :=
    div_pos (div_pos (by norm_num) (by linarith)) (by linarith)
  have hle_zero : (hRef t / (1 - hRef t)) * ((∑ i : Fin n, v t i) / (n : ℝ) - hRef t) ≤ 0 :=
    le_trans havg1 hEt_le
  have hdiff_le : (∑ i : Fin n, v t i) / (n : ℝ) - hRef t ≤ 0 :=
    nonpos_of_mul_nonpos_right hle_zero hratio_pos
  linarith

end Bio.nimfa_sis_decay_complete_graph_bound
