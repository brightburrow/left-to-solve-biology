import Mathlib
import Statements.«multitype-final-size-detailed-balance-k3»

/-!
Complete Lean 4 proof of `multitype-final-size-detailed-balance-k3`:
Interior maximisers of the multitype SIR final size under detailed balance
(Bizzotto–Ball–Britton 2026, Conjecture 3.1, `k = 3`, `|A| = 3`).

Proof structure:
1. Knaster–Tarski existence and uniqueness of the greatest fixed point `tau ∈ [0, 1]^3`
   of the monotone final-size operator, plus subsolution domination (`x ≤ F x → x ≤ tau`).
2. Subcritical extinction (`∀ i, r i ≤ 1 → tau = 0`) and supercritical positivity
   (`∃ i, 1 < r i` and interior maximiser `M > 0` ⇒ `∀ i, 0 < tau i < 1`, comparing against
   the diagonal admissible matrix `diag r`).
3. Symmetric positive-definiteness of the final-size Jacobian `K_{ij} = δ_{ij} π_i/(1-τ_i) - π_i M_{ij}`
   via the quadratic identity `vᵀ K v = ∑ (v_i/τ_i)² τ_i (K τ)_i + ½ ∑ S_{ij} τ_i τ_j (v_i/τ_i - v_j/τ_j)² > 0`,
   giving surjectivity of `K` on `Fin 3 → ℝ`.
4. Elementary 1D subsolution perturbation along each detailed-balance edge direction `H^{(ab)}`,
   avoiding multivariable IFT completely and yielding `(w_a - w_b)(τ_a - τ_b) = 0` for `K w = π`,
   hence a common constant `c > 0` with `1 / (1 - τ_i) - r_i = c` for all `i`.
5. Exact Theorem 3.5 identity at `λ = 1 / c > 0` and uniqueness of `λ` via strict antitonicity
   of the active terms (derivative `-1 / (λ (1 + λ r_i)²) < 0`).

Written by @brightburrow.
Builds-on: #49, #82.
-/

namespace Bio.multitype_final_size_detailed_balance_k3

/-! ### Section 1: Monotone final-size map and Knaster–Tarski greatest fixed point -/

noncomputable def finalSizeMap (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  1 - Real.exp (-(∑ i : Fin 3, pi i * x i * M i j / pi j))

def IsSubsol (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Prop :=
  (∀ k : Fin 3, 0 ≤ x k ∧ x k ≤ 1) ∧ ∀ k : Fin 3, x k ≤ finalSizeMap pi M x k

lemma finalSizeMap_mono (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hM : ∀ i j, 0 ≤ M i j)
    (x y : Fin 3 → ℝ) (hxy : ∀ i, x i ≤ y i) (j : Fin 3) :
    finalSizeMap pi M x j ≤ finalSizeMap pi M y j := by
  unfold finalSizeMap
  have hsum : (∑ i : Fin 3, pi i * x i * M i j / pi j) ≤
      ∑ i : Fin 3, pi i * y i * M i j / pi j := by
    apply Finset.sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (le_of_lt (hpi j))
    apply mul_le_mul_of_nonneg_right _ (hM i j)
    exact mul_le_mul_of_nonneg_left (hxy i) (le_of_lt (hpi i))
  have hexp : Real.exp (-(∑ i : Fin 3, pi i * y i * M i j / pi j)) ≤
      Real.exp (-(∑ i : Fin 3, pi i * x i * M i j / pi j)) :=
    Real.exp_le_exp.mpr (neg_le_neg hsum)
  linarith

lemma finalSizeMap_mem_Icc (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hM : ∀ i j, 0 ≤ M i j)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (j : Fin 3) :
    0 ≤ finalSizeMap pi M x j ∧ finalSizeMap pi M x j ≤ 1 := by
  unfold finalSizeMap
  have hsum : 0 ≤ ∑ i : Fin 3, pi i * x i * M i j / pi j := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hpi i)) (hx i)) (hM i j)) (le_of_lt (hpi j))
  have h1 : Real.exp (-(∑ i : Fin 3, pi i * x i * M i j / pi j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-(∑ i : Fin 3, pi i * x i * M i j / pi j)) := Real.exp_pos _
  constructor <;> linarith

lemma isSubsol_zero (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) :
    IsSubsol pi M (fun _ => 0) := by
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun k => ?_⟩
  simp [finalSizeMap]

noncomputable def gfpFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  sSup { y : ℝ | ∃ x : Fin 3 → ℝ, IsSubsol pi M x ∧ y = x j }

lemma gfpSet_nonempty (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    { y : ℝ | ∃ x : Fin 3 → ℝ, IsSubsol pi M x ∧ y = x j }.Nonempty :=
  ⟨0, fun _ => 0, isSubsol_zero pi M, rfl⟩

lemma gfpSet_bddAbove (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    BddAbove { y : ℝ | ∃ x : Fin 3 → ℝ, IsSubsol pi M x ∧ y = x j } := by
  refine ⟨1, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (hx.1 j).2

lemma le_gfpFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hx : IsSubsol pi M x) (j : Fin 3) :
    x j ≤ gfpFinalSize pi M j :=
  le_csSup (gfpSet_bddAbove pi M j) ⟨x, hx, rfl⟩

lemma isFinalSize_gfpFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hM : ∀ i j, 0 ≤ M i j) :
    IsFinalSize pi M (gfpFinalSize pi M) := by
  have hbounds : ∀ j : Fin 3, 0 ≤ gfpFinalSize pi M j ∧ gfpFinalSize pi M j ≤ 1 := by
    intro j
    refine ⟨le_gfpFinalSize pi M (fun _ => 0) (isSubsol_zero pi M) j, ?_⟩
    apply csSup_le (gfpSet_nonempty pi M j)
    rintro y ⟨x, hx, rfl⟩
    exact (hx.1 j).2
  have hsub : ∀ j : Fin 3, gfpFinalSize pi M j ≤ finalSizeMap pi M (gfpFinalSize pi M) j := by
    intro j
    apply csSup_le (gfpSet_nonempty pi M j)
    rintro y ⟨x, hx, rfl⟩
    exact le_trans (hx.2 j) (finalSizeMap_mono pi M hpi hM x (gfpFinalSize pi M)
      (fun i => le_gfpFinalSize pi M x hx i) j)
  have hF_sub : IsSubsol pi M (finalSizeMap pi M (gfpFinalSize pi M)) := by
    refine ⟨fun k => finalSizeMap_mem_Icc pi M hpi hM (gfpFinalSize pi M)
      (fun i => (hbounds i).1) k, fun k => ?_⟩
    exact finalSizeMap_mono pi M hpi hM (gfpFinalSize pi M)
      (finalSizeMap pi M (gfpFinalSize pi M)) hsub k
  have hsup : ∀ j : Fin 3, finalSizeMap pi M (gfpFinalSize pi M) j ≤ gfpFinalSize pi M j :=
    fun j => le_gfpFinalSize pi M _ hF_sub j
  refine ⟨hbounds, fun j => ?_, fun x hx hEq j => ?_⟩
  · have heq : gfpFinalSize pi M j = finalSizeMap pi M (gfpFinalSize pi M) j :=
      le_antisymm (hsub j) (hsup j)
    unfold finalSizeMap at heq
    linarith
  · have hx_sub : IsSubsol pi M x := ⟨hx, fun k => by
      have hk := hEq k; unfold finalSizeMap; linarith⟩
    exact le_gfpFinalSize pi M x hx_sub j

lemma isFinalSize_unique (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (tau₁ tau₂ : Fin 3 → ℝ) (h1 : IsFinalSize pi M tau₁) (h2 : IsFinalSize pi M tau₂) :
    tau₁ = tau₂ := by
  funext j
  exact le_antisymm (h2.2.2 tau₁ h1.1 h1.2.1 j) (h1.2.2 tau₂ h2.1 h2.2.1 j)

lemma existsUnique_isFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hM : ∀ i j, 0 ≤ M i j) :
    ∃! tau : Fin 3 → ℝ, IsFinalSize pi M tau :=
  ⟨gfpFinalSize pi M, isFinalSize_gfpFinalSize pi M hpi hM,
    fun _ h => isFinalSize_unique pi M _ _ h (isFinalSize_gfpFinalSize pi M hpi hM)⟩

lemma subsol_le_isFinalSize (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hM : ∀ i j, 0 ≤ M i j)
    (tau x : Fin 3 → ℝ) (htau : IsFinalSize pi M tau) (hx : IsSubsol pi M x) (j : Fin 3) :
    x j ≤ tau j := by
  have heq : tau = gfpFinalSize pi M :=
    isFinalSize_unique pi M tau _ htau (isFinalSize_gfpFinalSize pi M hpi hM)
  rw [heq]
  exact le_gfpFinalSize pi M x hx j

/-! ### Section 2: 1D derivative sign helper, subcritical extinction, supercritical positivity -/

lemma exists_pos_neg_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 0) (hd : HasDerivAt f d 0) (hd_neg : d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → f t < 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hball := Metric.tendsto_nhds.mp hd (-d / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨ε, hε, hprop⟩ := hball
  refine ⟨ε, hε, fun t ht0 htε => ?_⟩
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have hdist_lt : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε
  have hdist := hprop hdist_lt (Set.mem_compl_singleton_iff.mpr ht_ne)
  rw [Real.dist_eq, smul_eq_mul, zero_add, hf0, sub_zero] at hdist
  have hlt : t⁻¹ * f t < d / 2 := by
    have := (abs_lt.mp hdist).2
    linarith
  have hmul : t * (t⁻¹ * f t) < t * (d / 2) := mul_lt_mul_of_pos_left hlt ht0
  rw [mul_inv_cancel_left₀ ht_ne] at hmul
  nlinarith

lemma finalSize_eq_zero_of_le_one (pi r : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (htau : IsFinalSize pi M tau) (hr1 : ∀ i, r i ≤ 1) :
    ∀ i : Fin 3, tau i = 0 := by
  have hmax : ∃ j₀ : Fin 3, ∀ i : Fin 3, tau i ≤ tau j₀ := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ tau ⟨0, Finset.mem_univ _⟩
    exact ⟨j₀, fun i => hj₀ i (Finset.mem_univ _)⟩
  obtain ⟨j₀, hj₀⟩ := hmax
  have htau0 : tau j₀ = 0 := by
    by_contra hne
    have hpos : 0 < tau j₀ := lt_of_le_of_ne (htau.1 j₀).1 (Ne.symm hne)
    set s := ∑ i : Fin 3, pi i * tau i * M i j₀ / pi j₀
    have hs_eq : s = ∑ i : Fin 3, tau i * M j₀ i := by
      unfold s
      apply Finset.sum_congr rfl
      intro i _
      have hdb := hAdm.2.1 i j₀
      have hpj : pi j₀ ≠ 0 := ne_of_gt (hpi j₀)
      calc pi i * tau i * M i j₀ / pi j₀
          = tau i * (pi i * M i j₀) / pi j₀ := by ring
        _ = tau i * (pi j₀ * M j₀ i) / pi j₀ := by rw [hdb]
        _ = tau i * M j₀ i := by field_simp [hpj]
    have hs_le : s ≤ tau j₀ := by
      rw [hs_eq]
      calc (∑ i : Fin 3, tau i * M j₀ i)
          ≤ ∑ i : Fin 3, tau j₀ * M j₀ i := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_right (hj₀ i) (hAdm.1 j₀ i)
        _ = tau j₀ * ∑ i : Fin 3, M j₀ i := by rw [← Finset.mul_sum]
        _ = tau j₀ * r j₀ := by rw [hAdm.2.2 j₀]
        _ ≤ tau j₀ * 1 := mul_le_mul_of_nonneg_left (hr1 j₀) (le_of_lt hpos)
        _ = tau j₀ := mul_one _
    have heq := htau.2.1 j₀
    change 1 - tau j₀ = Real.exp (-s) at heq
    by_cases hs0 : s = 0
    · rw [hs0, neg_zero, Real.exp_zero] at heq
      linarith
    · have hlt : -s + 1 < Real.exp (-s) := Real.add_one_lt_exp (neg_ne_zero.mpr hs0)
      linarith
  intro i
  exact le_antisymm (le_trans (hj₀ i) (le_of_eq htau0)) (htau.1 i).1

lemma diag_admissible (pi r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) :
    AdmissibleDB pi r (fun i j => if i = j then r i else 0) := by
  refine ⟨fun i j => by dsimp only; split_ifs <;> linarith [hr i], fun i j => ?_, fun i => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp

lemma exists_pos_subsol_1d {a : ℝ} (ha : 1 < a) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ 1 - Real.exp (-a * t) := by
  let f : ℝ → ℝ := fun t => t - (1 - Real.exp (-a * t))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : HasDerivAt f (1 - a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * 0) * (-a)) 0 :=
      h1.exp
    simp only [mul_zero, Real.exp_zero, one_mul] at h2
    have h3 : HasDerivAt (fun t : ℝ => (1 : ℝ) - Real.exp (-a * t)) (0 - (-a)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
    have h4 : HasDerivAt f (1 - (0 - (-a))) 0 := (hasDerivAt_id (0 : ℝ)).sub h3
    convert h4 using 1
    ring
  obtain ⟨ε, hε, hneg⟩ := exists_pos_neg_of_hasDerivAt_neg hf0 hderiv (by linarith)
  refine ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    le_trans (min_le_right _ _) (by norm_num), ?_⟩
  have hlt := hneg (min (ε / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simp only [f] at hlt
  linarith

lemma interior_maximiser_tau_pos_lt_one (pi r : Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hr : ∀ i, 0 < r i)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (htau : IsFinalSize pi M tau)
    (hMax : ∀ (M' : Fin 3 → Fin 3 → ℝ) (tau' : Fin 3 → ℝ),
      AdmissibleDB pi r M' → IsFinalSize pi M' tau' →
      (∑ j : Fin 3, pi j * tau' j) ≤ ∑ j : Fin 3, pi j * tau j)
    (hInt : ∀ i j : Fin 3, 0 < M i j)
    (hSuper : ∃ i : Fin 3, 1 < r i) :
    ∀ i : Fin 3, 0 < tau i ∧ tau i < 1 := by
  obtain ⟨i₀, hi₀⟩ := hSuper
  obtain ⟨t₀, ht0_pos, ht0_le1, ht0_sub⟩ := exists_pos_subsol_1d hi₀
  let Mdiag : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then r i else 0
  have hAdmD : AdmissibleDB pi r Mdiag := diag_admissible pi r hr
  obtain ⟨tauD, htauD, _⟩ := existsUnique_isFinalSize pi Mdiag hpi hAdmD.1
  let x₀ : Fin 3 → ℝ := fun k => if k = i₀ then t₀ else 0
  have hx0_sub : IsSubsol pi Mdiag x₀ := by
    refine ⟨fun k => by simp only [x₀]; split_ifs <;> constructor <;> linarith, fun k => ?_⟩
    by_cases hk : k = i₀
    · subst hk
      simp only [x₀, ↓reduceIte, finalSizeMap, Mdiag]
      have hsum : (∑ i : Fin 3, pi i * (if i = k then t₀ else 0) * (if i = k then r i else 0) / pi k) =
          r k * t₀ := by
        rw [Finset.sum_eq_single k]
        · have hpk : pi k ≠ 0 := ne_of_gt (hpi k)
          simp only [↓reduceIte]; field_simp [hpk]
        · intro i _ hik; simp [hik]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum]
      simpa [mul_comm] using ht0_sub
    · simp only [x₀, hk, ↓reduceIte]
      exact (finalSizeMap_mem_Icc pi Mdiag hpi hAdmD.1 x₀
        (fun i => by simp only [x₀]; split_ifs <;> linarith) k).1
  have htauD_i0 : t₀ ≤ tauD i₀ := by
    have := subsol_le_isFinalSize pi Mdiag hpi hAdmD.1 tauD x₀ htauD hx0_sub i₀
    simpa [x₀] using this
  have hbarD_pos : 0 < ∑ j : Fin 3, pi j * tauD j := by
    have hterm : pi i₀ * t₀ ≤ pi i₀ * tauD i₀ :=
      mul_le_mul_of_nonneg_left htauD_i0 (le_of_lt (hpi i₀))
    have hle : pi i₀ * tauD i₀ ≤ ∑ j : Fin 3, pi j * tauD j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hpi j)) (htauD.1 j).1) (Finset.mem_univ i₀)
    have hprod : 0 < pi i₀ * t₀ := mul_pos (hpi i₀) ht0_pos
    linarith
  have hbar_pos : 0 < ∑ j : Fin 3, pi j * tau j :=
    lt_of_lt_of_le hbarD_pos (hMax Mdiag tauD hAdmD htauD)
  have hex_pos : ∃ j₁ : Fin 3, 0 < tau j₁ := by
    by_contra h
    push Not at h
    have hsum0 : (∑ j : Fin 3, pi j * tau j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hpi j)) (h j)
    linarith
  obtain ⟨j₁, hj₁⟩ := hex_pos
  intro j
  have hEqj := htau.2.1 j
  have hexp_pos : 0 < Real.exp (-(∑ i : Fin 3, pi i * tau i * M i j / pi j)) := Real.exp_pos _
  have hsum_pos : 0 < ∑ i : Fin 3, pi i * tau i * M i j / pi j := by
    have hterm : 0 < pi j₁ * tau j₁ * M j₁ j / pi j :=
      div_pos (mul_pos (mul_pos (hpi j₁) hj₁) (hInt j₁ j)) (hpi j)
    have hle : pi j₁ * tau j₁ * M j₁ j / pi j ≤ ∑ i : Fin 3, pi i * tau i * M i j / pi j :=
      Finset.single_le_sum
        (fun i _ => div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hpi i)) (htau.1 i).1) (hAdm.1 i j))
          (le_of_lt (hpi j)))
        (Finset.mem_univ j₁)
    linarith
  have hexp_lt1 : Real.exp (-(∑ i : Fin 3, pi i * tau i * M i j / pi j)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  constructor <;> linarith

/-! ### Section 3: Symmetric positive-definite Jacobian `K` and invertibility -/

lemma scalar_log_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < t / (1 - t) + Real.log (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith
  have hinv_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr h1mt
  have hinv_ne : (1 - t)⁻¹ ≠ 1 := by
    intro h
    have h1 : 1 - t = 1 := by
      have := congr_arg Inv.inv h
      simpa using this
    linarith
  have hlog : Real.log (1 - t)⁻¹ < (1 - t)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at hlog
  have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [ne_of_gt h1mt]
    ring
  linarith

noncomputable def Kmat (pi : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (tau : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v j := pi j / (1 - tau j) * v j - ∑ i : Fin 3, pi i * M i j * v i
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ i : Fin 3, pi i * M i j * (c * v i)) = c * ∑ i : Fin 3, pi i * M i j * v i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum]; ring

lemma Kmat_symm (pi r : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau u v : Fin 3 → ℝ) :
    (∑ j : Fin 3, u j * Kmat pi M tau v j) = ∑ j : Fin 3, v j * Kmat pi M tau u j := by
  simp only [Kmat, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro j _; ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have hdb := hAdm.2.1 j i
    calc u i * (pi j * M j i * v j) = (pi j * M j i) * u i * v j := by ring
      _ = (pi i * M i j) * u i * v j := by rw [hdb]
      _ = v j * (pi i * M i j * u i) := by ring

lemma sum_S_tau_eq_neg_pi_log (pi : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (tau : Fin 3 → ℝ)
    (hEq : FinalSizeEq pi M tau) (j : Fin 3) :
    (∑ i : Fin 3, pi i * M i j * tau i) = -pi j * Real.log (1 - tau j) := by
  have hj := hEq j
  have hlog : Real.log (1 - tau j) = -(∑ i : Fin 3, pi i * tau i * M i j / pi j) := by
    rw [hj, Real.log_exp]
  have hpj : pi j ≠ 0 := ne_of_gt (hpi j)
  have hsum : (∑ i : Fin 3, pi i * tau i * M i j / pi j) =
      (∑ i : Fin 3, pi i * M i j * tau i) / pi j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hlog, hsum]
  field_simp [hpj]

lemma Kmat_apply_tau_pos (pi : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (tau : Fin 3 → ℝ)
    (hEq : FinalSizeEq pi M tau) (htau : ∀ i, 0 < tau i ∧ tau i < 1) (j : Fin 3) :
    0 < Kmat pi M tau tau j := by
  simp only [Kmat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_S_tau_eq_neg_pi_log pi hpi M tau hEq j]
  have h1 : pi j / (1 - tau j) * tau j - -pi j * Real.log (1 - tau j) =
      pi j * (tau j / (1 - tau j) + Real.log (1 - tau j)) := by ring
  rw [h1]
  exact mul_pos (hpi j) (scalar_log_pos (htau j).1 (htau j).2)

lemma Kmat_quad_identity (pi r : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau v : Fin 3 → ℝ) (htau_ne : ∀ i, tau i ≠ 0) :
    (∑ j : Fin 3, v j * Kmat pi M tau v j) =
      (∑ j : Fin 3, (v j / tau j) ^ 2 * tau j * Kmat pi M tau tau j) +
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        pi i * M i j * tau i * tau j * (v i / tau i - v j / tau j) ^ 2 := by
  have h1 : ∀ j : Fin 3,
      (v j / tau j) ^ 2 * tau j * Kmat pi M tau tau j =
        pi j / (1 - tau j) * v j ^ 2 - (v j / tau j) ^ 2 * tau j * ∑ i : Fin 3, pi i * M i j * tau i := by
    intro j
    simp only [Kmat, LinearMap.coe_mk, AddHom.coe_mk]
    have ht : tau j ≠ 0 := htau_ne j
    field_simp [ht]
  have h2 : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        pi i * M i j * tau i * tau j * (v i / tau i - v j / tau j) ^ 2 =
      (∑ j : Fin 3, (v j / tau j) ^ 2 * tau j * ∑ i : Fin 3, pi i * M i j * tau i) -
      ∑ j : Fin 3, v j * ∑ i : Fin 3, pi i * M i j * v i := by
    have hexpand : ∀ i j : Fin 3,
        pi i * M i j * tau i * tau j * (v i / tau i - v j / tau j) ^ 2 =
        pi i * M i j * tau i * tau j * (v i / tau i) ^ 2 +
        pi i * M i j * tau i * tau j * (v j / tau j) ^ 2 -
        2 * (v j * (pi i * M i j * v i)) := by
      intro i j
      have hti : tau i ≠ 0 := htau_ne i
      have htj : tau j ≠ 0 := htau_ne j
      field_simp [hti, htj]
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsym : (∑ i : Fin 3, ∑ j : Fin 3, pi i * M i j * tau i * tau j * (v i / tau i) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3, pi i * M i j * tau i * tau j * (v j / tau j) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      have hdb := hAdm.2.1 i j
      calc pi i * M i j * tau i * tau j * (v i / tau i) ^ 2
          = (pi i * M i j) * tau j * tau i * (v i / tau i) ^ 2 := by ring
        _ = (pi j * M j i) * tau j * tau i * (v i / tau i) ^ 2 := by rw [hdb]
        _ = pi j * M j i * tau j * tau i * (v i / tau i) ^ 2 := by ring
    have htermB : (∑ i : Fin 3, ∑ j : Fin 3, pi i * M i j * tau i * tau j * (v j / tau j) ^ 2) =
        ∑ j : Fin 3, (v j / tau j) ^ 2 * tau j * ∑ i : Fin 3, pi i * M i j * tau i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have htermC : (∑ i : Fin 3, ∑ j : Fin 3, 2 * (v j * (pi i * M i j * v i))) =
        2 * ∑ j : Fin 3, v j * ∑ i : Fin 3, pi i * M i j * v i := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsym, htermB, htermC]
    ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, h2]
  simp only [Kmat, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
  have hdiag : (∑ j : Fin 3, v j * (pi j / (1 - tau j) * v j)) =
      ∑ j : Fin 3, pi j / (1 - tau j) * v j ^ 2 := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hdiag]; ring

lemma Kmat_quad_pos (pi r : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (hEq : FinalSizeEq pi M tau) (htau : ∀ i, 0 < tau i ∧ tau i < 1)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    0 < ∑ j : Fin 3, v j * Kmat pi M tau v j := by
  rw [Kmat_quad_identity pi r M hAdm tau v (fun i => ne_of_gt (htau i).1)]
  have hpair_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      pi i * M i j * tau i * tau j * (v i / tau i - v j / tau j) ^ 2 := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hpi i)) (hAdm.1 i j))
      (le_of_lt (htau i).1)) (le_of_lt (htau j).1)) (sq_nonneg _)
  have hex : ∃ j₀ : Fin 3, v j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hfirst_pos : 0 < ∑ j : Fin 3, (v j / tau j) ^ 2 * tau j * Kmat pi M tau tau j := by
    have hterm_pos : 0 < (v j₀ / tau j₀) ^ 2 * tau j₀ * Kmat pi M tau tau j₀ :=
      mul_pos (mul_pos (sq_pos_of_ne_zero (div_ne_zero hj₀ (ne_of_gt (htau j₀).1)))
        (htau j₀).1) (Kmat_apply_tau_pos pi hpi M tau hEq htau j₀)
    have hle : (v j₀ / tau j₀) ^ 2 * tau j₀ * Kmat pi M tau tau j₀ ≤
        ∑ j : Fin 3, (v j / tau j) ^ 2 * tau j * Kmat pi M tau tau j :=
      Finset.single_le_sum
        (f := fun j => (v j / tau j) ^ 2 * tau j * Kmat pi M tau tau j)
        (fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (htau j).1))
          (le_of_lt (Kmat_apply_tau_pos pi hpi M tau hEq htau j)))
        (Finset.mem_univ j₀)
    linarith
  linarith

lemma Kmat_surjective (pi r : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (hEq : FinalSizeEq pi M tau) (htau : ∀ i, 0 < tau i ∧ tau i < 1) :
    Function.Surjective (Kmat pi M tau) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have hpos := Kmat_quad_pos pi r hpi M hAdm tau hEq htau v hne
  simp [hv] at hpos

/-! ### Section 4: Subsolution perturbation along detailed-balance edge directions -/

def Hdir (a b i j : Fin 3) : ℝ :=
  (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0) -
  (if i = a ∧ j = a then 1 else 0) - (if i = b ∧ j = b then 1 else 0)

lemma Hdir_symm (a b i j : Fin 3) : Hdir a b i j = Hdir a b j i := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Hdir]

lemma Hdir_row_sum (a b i : Fin 3) (hab : a ≠ b) : (∑ j : Fin 3, Hdir a b i j) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp_all [Hdir]

lemma Hdir_abs_le_one (a b i j : Fin 3) (hab : a ≠ b) : |Hdir a b i j| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [Hdir]

lemma Hdir_bilin (a b : Fin 3) (hab : a ≠ b) (w tau : Fin 3 → ℝ) :
    (∑ j : Fin 3, w j * ∑ i : Fin 3, Hdir a b i j * tau i) = -(w a - w b) * (tau a - tau b) := by
  fin_cases a <;> fin_cases b <;> simp_all [Hdir, Fin.sum_univ_three] <;> ring

lemma subsolution_kkt_orthog (pi r : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (htau : IsFinalSize pi M tau) (htau_pos : ∀ i, 0 < tau i ∧ tau i < 1)
    (hMax : ∀ (M' : Fin 3 → Fin 3 → ℝ) (tau' : Fin 3 → ℝ),
      AdmissibleDB pi r M' → IsFinalSize pi M' tau' →
      (∑ j : Fin 3, pi j * tau' j) ≤ ∑ j : Fin 3, pi j * tau j)
    (hInt : ∀ i j : Fin 3, 0 < M i j)
    (w : Fin 3 → ℝ) (hw : Kmat pi M tau w = pi)
    (a b : Fin 3) (hab : a ≠ b) :
    (w a - w b) * (tau a - tau b) = 0 := by
  by_contra hne
  set val := -(w a - w b) * (tau a - tau b)
  have hval_ne : val ≠ 0 := by
    intro h; apply hne; linarith
  let σ : ℝ := if 0 < val then 1 else -1
  have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσval_pos : 0 < σ * val := by
    simp only [σ]
    split_ifs with h
    · linarith
    · have : val < 0 := lt_of_le_of_ne (not_lt.mp h) hval_ne
      nlinarith
  let H' : Fin 3 → Fin 3 → ℝ := fun i j => σ * Hdir a b i j
  let rhsH : Fin 3 → ℝ := fun j => ∑ i : Fin 3, H' i j * tau i
  obtain ⟨v, hv⟩ := Kmat_surjective pi r hpi M hAdm tau htau.2.1 htau_pos rhsH
  have hpi_v : (∑ j : Fin 3, pi j * v j) = σ * val := by
    calc (∑ j : Fin 3, pi j * v j)
        = ∑ j : Fin 3, Kmat pi M tau w j * v j := by rw [hw]
      _ = ∑ j : Fin 3, v j * Kmat pi M tau w j := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j : Fin 3, w j * Kmat pi M tau v j := (Kmat_symm pi r M hAdm tau w v).symm
      _ = ∑ j : Fin 3, w j * rhsH j := by rw [hv]
      _ = σ * ∑ j : Fin 3, w j * ∑ i : Fin 3, Hdir a b i j * tau i := by
          simp only [rhsH, H', Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _; ring
      _ = σ * val := by rw [Hdir_bilin a b hab w tau]
  have hpi_v_pos : 0 < ∑ j : Fin 3, pi j * v j := by rw [hpi_v]; exact hσval_pos
  have hpi_tau_pos : 0 < ∑ j : Fin 3, pi j * tau j := by
    have h0 : 0 < pi 0 * tau 0 := mul_pos (hpi 0) (htau_pos 0).1
    have hle : pi 0 * tau 0 ≤ ∑ j : Fin 3, pi j * tau j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hpi j)) (le_of_lt (htau_pos j).1))
        (Finset.mem_univ 0)
    linarith
  let δ : ℝ := (∑ j : Fin 3, pi j * v j) / (2 * ∑ j : Fin 3, pi j * tau j)
  have hδ_pos : 0 < δ := div_pos hpi_v_pos (by linarith)
  let d : Fin 3 → ℝ := fun j => v j - δ * tau j
  have hpi_d_pos : 0 < ∑ j : Fin 3, pi j * d j := by
    have hsum : (∑ j : Fin 3, pi j * d j) =
        (∑ j : Fin 3, pi j * v j) - δ * ∑ j : Fin 3, pi j * tau j := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]
    have hne_tau : (∑ j : Fin 3, pi j * tau j) ≠ 0 := ne_of_gt hpi_tau_pos
    have hmul : δ * (∑ j : Fin 3, pi j * tau j) = (∑ j : Fin 3, pi j * v j) / 2 := by
      unfold δ; field_simp [hne_tau]
    linarith
  -- For each `j`, build `ε_j > 0` where residual `G_j(ε) < 0` on `(0, ε_j)`.
  have hG_neg : ∀ j : Fin 3, ∃ εj : ℝ, 0 < εj ∧ ∀ ε : ℝ, 0 < ε → ε < εj →
      -pi j * Real.log (1 - (tau j + ε * d j)) -
        ∑ i : Fin 3, (pi i * M i j + ε * H' i j) * (tau i + ε * d i) < 0 := by
    intro j
    let G : ℝ → ℝ := fun ε =>
      -pi j * Real.log (1 - (tau j + ε * d j)) -
        ∑ i : Fin 3, (pi i * M i j + ε * H' i j) * (tau i + ε * d i)
    have hG0 : G 0 = 0 := by
      simp only [G, zero_mul, add_zero]
      rw [sum_S_tau_eq_neg_pi_log pi hpi M tau htau.2.1 j]
      ring
    have hderiv_log : HasDerivAt (fun ε : ℝ => -pi j * Real.log (1 - (tau j + ε * d j)))
        (pi j / (1 - tau j) * d j) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ => 1 - (tau j + ε * d j)) (-d j) 0 := by
        have h1 : HasDerivAt (fun ε : ℝ => ε * d j) (d j) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (d j)
        have h2 : HasDerivAt (fun ε : ℝ => tau j + ε * d j) (0 + d j) 0 :=
          (hasDerivAt_const (0 : ℝ) (tau j)).add h1
        have h3 : HasDerivAt (fun ε : ℝ => 1 - (tau j + ε * d j)) (0 - (0 + d j)) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
        convert h3 using 1; ring
      have h1mt_ne : 1 - (tau j + 0 * d j) ≠ 0 := by
        simp only [zero_mul, add_zero]; linarith [(htau_pos j).2]
      have hlog : HasDerivAt (fun ε : ℝ => Real.log (1 - (tau j + ε * d j)))
          ((-d j) / (1 - tau j)) 0 := by
        have h := hlin.log h1mt_ne
        simpa only [zero_mul, add_zero] using h
      have hmul := hlog.const_mul (-pi j)
      exact hmul.congr_deriv (by ring)
    have hderiv_sum : HasDerivAt
        (fun ε : ℝ => ∑ i : Fin 3, (pi i * M i j + ε * H' i j) * (tau i + ε * d i))
        (∑ i : Fin 3, (H' i j * tau i + pi i * M i j * d i)) 0 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          HasDerivAt (fun ε : ℝ => (pi i * M i j + ε * H' i j) * (tau i + ε * d i))
            (H' i j * tau i + pi i * M i j * d i) 0 := by
        intro i _
        have ha1 : HasDerivAt (fun ε : ℝ => pi i * M i j + ε * H' i j) (H' i j) 0 :=
          ((hasDerivAt_const (0 : ℝ) (pi i * M i j)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (H' i j))).congr_deriv (by ring)
        have hb1 : HasDerivAt (fun ε : ℝ => tau i + ε * d i) (d i) 0 :=
          ((hasDerivAt_const (0 : ℝ) (tau i)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (d i))).congr_deriv (by ring)
        exact (ha1.fun_mul hb1).congr_deriv (by ring)
      exact HasDerivAt.fun_sum hterm
    have hderiv_G : HasDerivAt G (-δ * Kmat pi M tau tau j) 0 := by
      have hsub := hderiv_log.fun_sub hderiv_sum
      refine hsub.congr_deriv ?_
      have hKd : Kmat pi M tau d j = rhsH j - δ * Kmat pi M tau tau j := by
        have hd_eq : d = v - δ • tau := by funext k; simp [d]
        rw [hd_eq, map_sub, map_smul, hv]
        simp
      have hKd_unfold : Kmat pi M tau d j =
          pi j / (1 - tau j) * d j - ∑ i : Fin 3, pi i * M i j * d i := rfl
      rw [Finset.sum_add_distrib]
      change pi j / (1 - tau j) * d j - (rhsH j + ∑ i : Fin 3, pi i * M i j * d i) =
        -δ * Kmat pi M tau tau j
      linarith
    have hderiv_neg : -δ * Kmat pi M tau tau j < 0 := by
      have hKt := Kmat_apply_tau_pos pi hpi M tau htau.2.1 htau_pos j
      nlinarith
    exact exists_pos_neg_of_hasDerivAt_neg hG0 hderiv_G hderiv_neg
  obtain ⟨ε0, hε0, hG0⟩ := hG_neg 0
  obtain ⟨ε1, hε1, hG1⟩ := hG_neg 1
  obtain ⟨ε2, hε2, hG2⟩ := hG_neg 2
  -- Choose positive `ε` small enough for admissibility, `[0, 1]^3`, and all 3 strict inequalities.
  have hS_min : ∃ smin : ℝ, 0 < smin ∧ ∀ i j : Fin 3, smin ≤ pi i * M i j := by
    let Slist : Finset (Fin 3 × Fin 3) := Finset.univ
    obtain ⟨⟨i0, j0⟩, _, hmin⟩ := Finset.exists_min_image Slist (fun p => pi p.1 * M p.1 p.2)
      ⟨(0, 0), Finset.mem_univ _⟩
    exact ⟨pi i0 * M i0 j0, mul_pos (hpi i0) (hInt i0 j0),
      fun i j => hmin (i, j) (Finset.mem_univ _)⟩
  obtain ⟨smin, hsmin_pos, hsmin_le⟩ := hS_min
  have hbox_min : ∃ bmin : ℝ, 0 < bmin ∧ ∀ j : Fin 3,
      bmin * (|d j| + 1) ≤ min (tau j) (1 - tau j) := by
    let f : Fin 3 → ℝ := fun j => min (tau j) (1 - tau j) / (|d j| + 1)
    obtain ⟨j0, _, hmin⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
    have hf_pos : 0 < f j0 := div_pos (lt_min (htau_pos j0).1 (by linarith [(htau_pos j0).2]))
      (by linarith [abs_nonneg (d j0)])
    refine ⟨f j0, hf_pos, fun j => ?_⟩
    have hle := hmin j (Finset.mem_univ _)
    have hden : 0 < |d j| + 1 := by linarith [abs_nonneg (d j)]
    exact (le_div_iff₀ hden).mp hle
  obtain ⟨bmin, hbmin_pos, hbmin_le⟩ := hbox_min
  set ε : ℝ := min (min (min ε0 ε1) ε2) (min (smin / 2) (bmin / 2))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (lt_min hε0 hε1) hε2) (lt_min (by linarith) (by linarith))
  -- Use half of that minimum so strict `<` holds effortlessly.
  set ε' : ℝ := ε / 2 with hε'_def
  have hε'_pos : 0 < ε' := by linarith
  have hε'_lt0 : ε' < ε0 := by
    have : ε ≤ ε0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hε'_lt1 : ε' < ε1 := by
    have : ε ≤ ε1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε'_lt2 : ε' < ε2 := by
    have : ε ≤ ε2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hε'_smin : ε' ≤ smin / 2 := by
    have : ε ≤ smin / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hε'_bmin : ε' ≤ bmin / 2 := by
    have : ε ≤ bmin / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  let M' : Fin 3 → Fin 3 → ℝ := fun i j => (pi i * M i j + ε' * H' i j) / pi i
  have hAdm' : AdmissibleDB pi r M' := by
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
    · apply div_nonneg _ (le_of_lt (hpi i))
      have hH_le : |H' i j| ≤ 1 := by
        simp only [H', abs_mul, hσ_abs, one_mul]
        exact Hdir_abs_le_one a b i j hab
      have h1 : -1 ≤ H' i j := (abs_le.mp hH_le).1
      have h2 := hsmin_le i j
      nlinarith
    · have hpi_ne : pi i ≠ 0 := ne_of_gt (hpi i)
      have hpj_ne : pi j ≠ 0 := ne_of_gt (hpi j)
      simp only [M']
      rw [mul_div_cancel₀ _ hpi_ne, mul_div_cancel₀ _ hpj_ne, hAdm.2.1 i j]
      simp only [H', Hdir_symm a b i j]
    · have hpi_ne : pi i ≠ 0 := ne_of_gt (hpi i)
      simp only [M', ← Finset.sum_div, Finset.sum_add_distrib]
      have hsum1 : (∑ j : Fin 3, pi i * M i j) = pi i * r i := by
        rw [← Finset.mul_sum, hAdm.2.2 i]
      have hsum2 : (∑ j : Fin 3, ε' * H' i j) = 0 := by
        simp only [H', ← Finset.mul_sum, Hdir_row_sum a b i hab, mul_zero]
      rw [hsum1, hsum2, add_zero, mul_div_cancel_left₀ _ hpi_ne]
  let x' : Fin 3 → ℝ := fun j => tau j + ε' * d j
  have hx'_in : ∀ j : Fin 3, 0 < x' j ∧ x' j < 1 := by
    intro j
    have hb := hbmin_le j
    have hstep : ε' * |d j| < min (tau j) (1 - tau j) := by
      have h1 : ε' * |d j| ≤ (bmin / 2) * |d j| := mul_le_mul_of_nonneg_right hε'_bmin (abs_nonneg _)
      have h2 : (bmin / 2) * |d j| < bmin * (|d j| + 1) := by nlinarith [abs_nonneg (d j)]
      linarith
    have hlt1 : ε' * d j < 1 - tau j := by
      have : ε' * d j ≤ ε' * |d j| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε'_pos)
      linarith [min_le_right (tau j) (1 - tau j)]
    have hlt2 : -(ε' * d j) < tau j := by
      have : -(ε' * d j) ≤ ε' * |d j| := by
        have := neg_le_abs (d j)
        nlinarith
      linarith [min_le_left (tau j) (1 - tau j)]
    simp only [x']
    constructor <;> linarith
  have hx'_sub : IsSubsol pi M' x' := by
    refine ⟨fun j => ⟨le_of_lt (hx'_in j).1, le_of_lt (hx'_in j).2⟩, fun j => ?_⟩
    have hGj : -pi j * Real.log (1 - x' j) - ∑ i : Fin 3, (pi i * M i j + ε' * H' i j) * x' i < 0 := by
      fin_cases j
      · exact hG0 ε' hε'_pos hε'_lt0
      · exact hG1 ε' hε'_pos hε'_lt1
      · exact hG2 ε' hε'_pos hε'_lt2
    have hS'_eq : (∑ i : Fin 3, (pi i * M i j + ε' * H' i j) * x' i) / pi j =
        ∑ i : Fin 3, pi i * x' i * M' i j / pi j := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      have hpi_ne : pi i ≠ 0 := ne_of_gt (hpi i)
      simp only [M']
      field_simp [hpi_ne]
    have hlog_lt : -(∑ i : Fin 3, pi i * x' i * M' i j / pi j) < Real.log (1 - x' j) := by
      rw [← hS'_eq]
      have hpj : 0 < pi j := hpi j
      rw [neg_lt, lt_div_iff₀ hpj]
      linarith
    have hexp_lt : Real.exp (-(∑ i : Fin 3, pi i * x' i * M' i j / pi j)) < 1 - x' j := by
      calc Real.exp (-(∑ i : Fin 3, pi i * x' i * M' i j / pi j))
          < Real.exp (Real.log (1 - x' j)) := Real.exp_lt_exp.mpr hlog_lt
        _ = 1 - x' j := Real.exp_log (by linarith [(hx'_in j).2])
    unfold finalSizeMap
    linarith
  obtain ⟨tau', htau', _⟩ := existsUnique_isFinalSize pi M' hpi hAdm'.1
  have hle_tau' : ∀ j : Fin 3, x' j ≤ tau' j :=
    fun j => subsol_le_isFinalSize pi M' hpi hAdm'.1 tau' x' htau' hx'_sub j
  have hsum_gt : (∑ j : Fin 3, pi j * tau j) < ∑ j : Fin 3, pi j * tau' j := by
    have h1 : (∑ j : Fin 3, pi j * x' j) ≤ ∑ j : Fin 3, pi j * tau' j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hle_tau' j) (le_of_lt (hpi j)))
    have h2 : (∑ j : Fin 3, pi j * x' j) =
        (∑ j : Fin 3, pi j * tau j) + ε' * ∑ j : Fin 3, pi j * d j := by
      simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    have h3 : 0 < ε' * ∑ j : Fin 3, pi j * d j := mul_pos hε'_pos hpi_d_pos
    linarith
  have hmax_le := hMax M' tau' hAdm' htau'
  linarith

lemma exists_common_c (pi r : Fin 3 → ℝ)
    (hpi : ∀ i, 0 < pi i) (hpi_sum : ∑ i, pi i = 1)
    (M : Fin 3 → Fin 3 → ℝ) (hAdm : AdmissibleDB pi r M)
    (tau : Fin 3 → ℝ) (htau : IsFinalSize pi M tau) (htau_pos : ∀ i, 0 < tau i ∧ tau i < 1)
    (hMax : ∀ (M' : Fin 3 → Fin 3 → ℝ) (tau' : Fin 3 → ℝ),
      AdmissibleDB pi r M' → IsFinalSize pi M' tau' →
      (∑ j : Fin 3, pi j * tau' j) ≤ ∑ j : Fin 3, pi j * tau j)
    (hInt : ∀ i j : Fin 3, 0 < M i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : Fin 3, 1 / (1 - tau i) - r i = c := by
  by_cases hall_eq : tau 0 = tau 1 ∧ tau 1 = tau 2
  · -- All three `tau i` are equal to `u ∈ (0, 1)`.
    set u := tau 0
    have htau_u : ∀ i : Fin 3, tau i = u := by
      intro i; fin_cases i <;> [rfl; exact hall_eq.1.symm; exact (hall_eq.1.trans hall_eq.2).symm]
    have hu0 : 0 < u := (htau_pos 0).1
    have hu1 : u < 1 := (htau_pos 0).2
    have hr_eq : ∀ j : Fin 3, r j = -Real.log (1 - u) / u := by
      intro j
      have hS := sum_S_tau_eq_neg_pi_log pi hpi M tau htau.2.1 j
      simp_rw [htau_u] at hS
      have hsum : (∑ i : Fin 3, pi i * M i j * u) = pi j * r j * u := by
        calc (∑ i : Fin 3, pi i * M i j * u)
            = ∑ i : Fin 3, pi j * M j i * u := by
              apply Finset.sum_congr rfl; intro i _; rw [hAdm.2.1 i j]
          _ = pi j * (∑ i : Fin 3, M j i) * u := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = pi j * r j * u := by rw [hAdm.2.2 j]
      rw [hsum] at hS
      have hpj : pi j ≠ 0 := ne_of_gt (hpi j)
      have hu_ne : u ≠ 0 := ne_of_gt hu0
      have hcancel : r j * u = -Real.log (1 - u) :=
        mul_left_cancel₀ hpj (by linarith)
      rw [eq_div_iff hu_ne]
      exact hcancel
    refine ⟨1 / (1 - u) + Real.log (1 - u) / u, ?_, fun i => ?_⟩
    · have hpos := scalar_log_pos hu0 hu1
      have heq : 1 / (1 - u) + Real.log (1 - u) / u = (u / (1 - u) + Real.log (1 - u)) / u := by
        have hu_ne : u ≠ 0 := ne_of_gt hu0
        have h1mu : 1 - u ≠ 0 := by linarith
        field_simp [hu_ne, h1mu]
      rw [heq]
      exact div_pos hpos hu0
    · rw [htau_u i, hr_eq i]; ring
  · -- At least two `tau i` are distinct, so `w = K⁻¹ pi` is constant.
    obtain ⟨w, hw⟩ := Kmat_surjective pi r hpi M hAdm tau htau.2.1 htau_pos pi
    have horth : ∀ a b : Fin 3, a ≠ b → (w a - w b) * (tau a - tau b) = 0 :=
      fun a b hab => subsolution_kkt_orthog pi r hpi M hAdm tau htau htau_pos hMax hInt w hw a b hab
    have hw_const : ∀ i : Fin 3, w i = w 0 := by
      have h012 : w 0 = w 1 ∧ w 1 = w 2 := by
        by_cases h01 : tau 0 = tau 1
        · have h12 : tau 1 ≠ tau 2 := fun h => hall_eq ⟨h01, h⟩
          have h02 : tau 0 ≠ tau 2 := by rw [h01]; exact h12
          have ew12 : w 1 = w 2 := by
            have h := horth 1 2 (by decide)
            have hsub : tau 1 - tau 2 ≠ 0 := sub_ne_zero.mpr h12
            linarith [(mul_eq_zero.mp h).resolve_right hsub]
          have ew02 : w 0 = w 2 := by
            have h := horth 0 2 (by decide)
            have hsub : tau 0 - tau 2 ≠ 0 := sub_ne_zero.mpr h02
            linarith [(mul_eq_zero.mp h).resolve_right hsub]
          exact ⟨ew02.trans ew12.symm, ew12⟩
        · have ew01 : w 0 = w 1 := by
            have h := horth 0 1 (by decide)
            have hsub : tau 0 - tau 1 ≠ 0 := sub_ne_zero.mpr h01
            linarith [(mul_eq_zero.mp h).resolve_right hsub]
          by_cases h12 : tau 1 = tau 2
          · have h02 : tau 0 ≠ tau 2 := by rw [← h12]; exact h01
            have ew02 : w 0 = w 2 := by
              have h := horth 0 2 (by decide)
              have hsub : tau 0 - tau 2 ≠ 0 := sub_ne_zero.mpr h02
              linarith [(mul_eq_zero.mp h).resolve_right hsub]
            exact ⟨ew01, ew01.symm.trans ew02⟩
          · have ew12 : w 1 = w 2 := by
              have h := horth 1 2 (by decide)
              have hsub : tau 1 - tau 2 ≠ 0 := sub_ne_zero.mpr h12
              linarith [(mul_eq_zero.mp h).resolve_right hsub]
            exact ⟨ew01, ew12⟩
      intro i
      fin_cases i
      · rfl
      · exact h012.1.symm
      · exact (h012.1.trans h012.2).symm
    set lam := w 0
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw
      have h0eq : (0 : ℝ) = pi 0 := congr_fun hw 0
      linarith [hpi 0]
    have hlam_pos : 0 < lam := by
      have hquad := Kmat_quad_pos pi r hpi M hAdm tau htau.2.1 htau_pos w hw_ne
      rw [hw] at hquad
      have hsum : (∑ j : Fin 3, w j * pi j) = lam := by
        simp_rw [hw_const]
        rw [← Finset.mul_sum, hpi_sum, mul_one]
      linarith
    refine ⟨1 / lam, div_pos one_pos hlam_pos, fun j => ?_⟩
    have hj := congr_fun hw j
    simp only [Kmat, LinearMap.coe_mk, AddHom.coe_mk] at hj
    simp_rw [hw_const] at hj
    have hsumS : (∑ i : Fin 3, pi i * M i j * lam) = pi j * r j * lam := by
      calc (∑ i : Fin 3, pi i * M i j * lam)
          = ∑ i : Fin 3, pi j * M j i * lam := by
            apply Finset.sum_congr rfl; intro i _; rw [hAdm.2.1 i j]
        _ = pi j * (∑ i : Fin 3, M j i) * lam := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = pi j * r j * lam := by rw [hAdm.2.2 j]
    rw [hsumS] at hj
    have hpj : pi j ≠ 0 := ne_of_gt (hpi j)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have h1mt : 1 - tau j ≠ 0 := by linarith [(htau_pos j).2]
    field_simp [hpj, hlam_ne, h1mt] at hj ⊢
    linarith

/-! ### Section 5: Theorem 3.5 equation (11), uniqueness of `λ*`, and `taubar = tau*` -/

noncomputable def phiTerm (ri t : ℝ) : ℝ :=
  max (Real.log ((1 + t * ri) / t)) 0 - ri * max (1 - t / (1 + t * ri)) 0

noncomputable def phiRaw (ri t : ℝ) : ℝ :=
  Real.log ((1 + t * ri) / t) - ri * (1 - t / (1 + t * ri))

lemma phiRaw_hasDerivAt (ri : ℝ) (hri : 0 < ri) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phiRaw ri) (-1 / (t * (1 + t * ri) ^ 2)) t := by
  have hd_pos : 0 < 1 + t * ri := by nlinarith
  have hd_ne : 1 + t * ri ≠ 0 := ne_of_gt hd_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * ri) ri t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).mul_const ri)).congr_deriv (by ring)
  have hlog_eq : (fun s : ℝ => Real.log ((1 + s * ri) / s)) =ᶠ[nhds t]
      (fun s : ℝ => Real.log (1 + s * ri) - Real.log s) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht] with s hs
    have hs_pos : 0 < s := hs
    have hds : 0 < 1 + s * ri := by nlinarith
    exact Real.log_div (ne_of_gt hds) (ne_of_gt hs_pos)
  have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s * ri) / s)) (ri / (1 + t * ri) - t⁻¹) t := by
    have hsub := (h1.log hd_ne).fun_sub (Real.hasDerivAt_log ht_ne)
    exact hsub.congr_of_eventuallyEq hlog_eq
  have hfrac : HasDerivAt (fun s : ℝ => s / (1 + s * ri))
      ((1 * (1 + t * ri) - t * ri) / (1 + t * ri) ^ 2) t :=
    (hasDerivAt_id t).div h1 hd_ne
  have h2 : HasDerivAt (fun s : ℝ => ri * (1 - s / (1 + s * ri)))
      (ri * (0 - (1 * (1 + t * ri) - t * ri) / (1 + t * ri) ^ 2)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hfrac).const_mul ri
  exact (hlog.fun_sub h2).congr_deriv (by field_simp [ht_ne, hd_ne]; ring)

lemma phiTerm_eq_phiRaw {ri t : ℝ} (_hri : 0 < ri) (ht : 0 < t) (hact : t * (1 - ri) < 1) :
    phiTerm ri t = phiRaw ri t := by
  have hd_pos : 0 < 1 + t * ri := by nlinarith
  have hgt1 : 1 < (1 + t * ri) / t := by
    rw [one_lt_div ht]; linarith
  have hlog_nn : 0 ≤ Real.log ((1 + t * ri) / t) := le_of_lt (Real.log_pos hgt1)
  have hfrac_nn : 0 ≤ 1 - t / (1 + t * ri) := by
    have : t / (1 + t * ri) < 1 := by rw [div_lt_one hd_pos]; linarith
    linarith
  simp only [phiTerm, phiRaw, max_eq_left hlog_nn, max_eq_left hfrac_nn]

lemma phiTerm_eq_zero {ri t : ℝ} (hri : 0 < ri) (ht : 0 < t) (hinact : 1 ≤ t * (1 - ri)) :
    phiTerm ri t = 0 := by
  have hd_pos : 0 < 1 + t * ri := by nlinarith
  have hle1 : (1 + t * ri) / t ≤ 1 := by
    rw [div_le_one ht]; linarith
  have hlog_np : Real.log ((1 + t * ri) / t) ≤ 0 :=
    Real.log_nonpos (le_of_lt (div_pos hd_pos ht)) hle1
  have hfrac_np : 1 - t / (1 + t * ri) ≤ 0 := by
    have : 1 ≤ t / (1 + t * ri) := by rw [one_le_div hd_pos]; linarith
    linarith
  simp only [phiTerm, max_eq_right hlog_np, max_eq_right hfrac_np, mul_zero, sub_zero]

lemma phiRaw_strictAntiOn (ri : ℝ) (hri : 0 < ri) :
    StrictAntiOn (phiRaw ri) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro t ht
    exact (phiRaw_hasDerivAt ri hri ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(phiRaw_hasDerivAt ri hri ht).deriv]
    have hd_pos : 0 < 1 + t * ri := by nlinarith [Set.mem_Ioi.mp ht]
    have hden : 0 < t * (1 + t * ri) ^ 2 := mul_pos ht (sq_pos_of_pos hd_pos)
    exact div_neg_of_neg_of_pos (by norm_num) hden

lemma phiTerm_strictAntiOn_of_gt_one (ri : ℝ) (hri : 1 < ri) :
    StrictAntiOn (phiTerm ri) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_act : a * (1 - ri) < 1 := by nlinarith [Set.mem_Ioi.mp ha]
  have hb_act : b * (1 - ri) < 1 := by nlinarith [Set.mem_Ioi.mp hb]
  rw [phiTerm_eq_phiRaw (by linarith) ha ha_act, phiTerm_eq_phiRaw (by linarith) hb hb_act]
  exact phiRaw_strictAntiOn ri (by linarith) ha hb hab

lemma phiTerm_antitoneOn (ri : ℝ) (hri : 0 < ri) :
    AntitoneOn (phiTerm ri) (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases ha_in : 1 ≤ a * (1 - ri)
    · have h1mr : 0 < 1 - ri := by nlinarith [Set.mem_Ioi.mp ha]
      have hb_in : 1 ≤ b * (1 - ri) := by nlinarith
      rw [phiTerm_eq_zero hri ha ha_in, phiTerm_eq_zero hri hb hb_in]
    · push Not at ha_in
      by_cases hb_in : 1 ≤ b * (1 - ri)
      · rw [phiTerm_eq_phiRaw hri ha ha_in, phiTerm_eq_zero hri hb hb_in]
        have h1mr : 0 < 1 - ri := by nlinarith [Set.mem_Ioi.mp hb]
        set t0 := (1 - ri)⁻¹
        have ht0_pos : 0 < t0 := inv_pos.mpr h1mr
        have ha_lt_t0 : a < t0 := by
          rw [lt_inv_comm₀ (Set.mem_Ioi.mp ha) h1mr]
          have : a * (1 - ri) < 1 := ha_in
          have h1 := (lt_div_iff₀ (Set.mem_Ioi.mp ha)).mpr (by linarith : (1 - ri) * a < 1)
          simpa [div_eq_mul_inv] using h1
        have hphi_t0 : phiRaw ri t0 = 0 := by
          have h1mr_ne : 1 - ri ≠ 0 := ne_of_gt h1mr
          have hrat : (1 + t0 * ri) / t0 = 1 := by
            unfold t0; field_simp [h1mr_ne]; ring
          have hrat2 : t0 / (1 + t0 * ri) = 1 := by
            unfold t0; field_simp [h1mr_ne]; ring
          simp [phiRaw, hrat, hrat2]
        rw [← hphi_t0]
        exact le_of_lt (phiRaw_strictAntiOn ri hri ha ht0_pos ha_lt_t0)
      · push Not at hb_in
        rw [phiTerm_eq_phiRaw hri ha ha_in, phiTerm_eq_phiRaw hri hb hb_in]
        exact le_of_lt (phiRaw_strictAntiOn ri hri ha hb hlt)

lemma tauStarEq_unique (pi r : Fin 3 → ℝ) (hpi : ∀ i, 0 < pi i) (hr : ∀ i, 0 < r i)
    (hSuper : ∃ i : Fin 3, 1 < r i) (lam₁ lam₂ : ℝ)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (heq1 : TauStarEq pi r lam₁) (heq2 : TauStarEq pi r lam₂) :
    lam₁ = lam₂ := by
  let g : ℝ → ℝ := fun t => ∑ i : Fin 3, pi i * phiTerm (r i) t
  have hg_strict : StrictAntiOn g (Set.Ioi 0) := by
    obtain ⟨i₀, hi₀⟩ := hSuper
    intro a ha b hb hab
    unfold g
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (phiTerm_antitoneOn (r i) (hr i) ha hb (le_of_lt hab))
        (le_of_lt (hpi i))
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left (phiTerm_strictAntiOn_of_gt_one (r i₀) hi₀ ha hb hab) (hpi i₀)
  have hg_zero : ∀ t, TauStarEq pi r t → g t = 0 := by
    intro t ht
    unfold g phiTerm
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hrew : (∑ i : Fin 3, pi i * (r i * max (1 - t / (1 + t * r i)) 0)) =
        ∑ i : Fin 3, r i * pi i * max (1 - t / (1 + t * r i)) 0 := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hrew, ht, sub_self]
  have hg1 : g lam₁ = 0 := hg_zero lam₁ heq1
  have hg2 : g lam₂ = 0 := hg_zero lam₂ heq2
  rcases lt_trichotomy lam₁ lam₂ with hlt | heq | hgt
  · exfalso; have := hg_strict h1 h2 hlt; linarith
  · exact heq
  · exfalso; have := hg_strict h2 h1 hgt; linarith

/-! ### Section 6: Main theorem -/

theorem proof :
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
  intro pi r hpi hpi_sum hr M hAdm
  refine ⟨existsUnique_isFinalSize pi M hpi hAdm.1, fun tau htau hMax hInt => ?_⟩
  refine ⟨fun hr1 => finalSize_eq_zero_of_le_one pi r hpi M hAdm tau htau hr1, fun hSuper => ?_⟩
  have htau_pos : ∀ i : Fin 3, 0 < tau i ∧ tau i < 1 :=
    interior_maximiser_tau_pos_lt_one pi r hpi hr M hAdm tau htau hMax hInt hSuper
  obtain ⟨c, hc_pos, hc_eq⟩ :=
    exists_common_c pi r hpi hpi_sum M hAdm tau htau htau_pos hMax hInt
  set lam0 : ℝ := 1 / c
  have hlam0_pos : 0 < lam0 := div_pos one_pos hc_pos
  have htau_form : ∀ i : Fin 3, tau i = 1 - lam0 / (1 + lam0 * r i) := by
    intro i
    have hi := hc_eq i
    have h1mt : 1 - tau i ≠ 0 := by linarith [(htau_pos i).2]
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hcr_ne : c + r i ≠ 0 := ne_of_gt (by linarith [hc_pos, hr i])
    have hden : 1 + lam0 * r i ≠ 0 := ne_of_gt (by nlinarith [hr i, hlam0_pos])
    unfold lam0 at hden ⊢
    field_simp [h1mt, hc_ne, hcr_ne, hden] at hi ⊢
    nlinarith
  have hrat_form : ∀ i : Fin 3, (1 + lam0 * r i) / lam0 = (1 - tau i)⁻¹ := by
    intro i
    have hi := hc_eq i
    have h1mt : 1 - tau i ≠ 0 := by linarith [(htau_pos i).2]
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    unfold lam0
    field_simp [h1mt, hc_ne] at hi ⊢
    linarith
  have hTauStar0 : TauStarEq pi r lam0 := by
    unfold TauStarEq
    have hLHS : (∑ j : Fin 3, pi j * max (Real.log ((1 + lam0 * r j) / lam0)) 0) =
        ∑ j : Fin 3, (-pi j * Real.log (1 - tau j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hrat_form j, Real.log_inv]
      have hlog_neg : Real.log (1 - tau j) < 0 :=
        Real.log_neg (by linarith [(htau_pos j).2]) (by linarith [(htau_pos j).1])
      rw [max_eq_left (by linarith)]
      ring
    have hRHS : (∑ i : Fin 3, r i * pi i * max (1 - lam0 / (1 + lam0 * r i)) 0) =
        ∑ i : Fin 3, r i * pi i * tau i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← htau_form i, max_eq_left (le_of_lt (htau_pos i).1)]
    rw [hLHS, hRHS]
    have hsum_eq : (∑ j : Fin 3, (-pi j * Real.log (1 - tau j))) =
        ∑ j : Fin 3, ∑ i : Fin 3, pi i * M i j * tau i := by
      apply Finset.sum_congr rfl
      intro j _
      exact (sum_S_tau_eq_neg_pi_log pi hpi M tau htau.2.1 j).symm
    rw [hsum_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc (∑ j : Fin 3, pi i * M i j * tau i)
        = pi i * (∑ j : Fin 3, M i j) * tau i := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = r i * pi i * tau i := by rw [hAdm.2.2 i]; ring
  refine ⟨fun i => (htau_pos i).1, ⟨c, hc_pos, hc_eq⟩,
    ⟨lam0, ⟨hlam0_pos, hTauStar0⟩, fun lam' h' =>
      tauStarEq_unique pi r hpi hr hSuper lam' lam0 h'.1 hlam0_pos h'.2 hTauStar0⟩,
    fun lam hlam hEq => ?_⟩
  have hlam_eq : lam = lam0 :=
    tauStarEq_unique pi r hpi hr hSuper lam lam0 hlam hlam0_pos hEq hTauStar0
  rw [hlam_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [← htau_form i, max_eq_left (le_of_lt (htau_pos i).1)]

end Bio.multitype_final_size_detailed_balance_k3
