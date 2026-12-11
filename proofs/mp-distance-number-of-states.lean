import Mathlib
import Statements.«mp-distance-number-of-states»

/-!
Complete zero-`sorry` Lean 4 proof of `mp-distance-number-of-states`:
The sharp `d_MP(T₁, T₂) + 1` state bound for maximum parsimony distance between
phylogenetic trees (Fischer–Kelk–Vazquez Alferez 2025/2026 Conjecture).

Proof overview (formalizing the spanning-tree merger proof of @t-choudhury in PR #112):
1. Elementary properties of `edgeChanges`, `parsimonyScore`, `numStates`, and `dMP`,
   including relabelling monotonicity `parsimonyScore G leaf (φ ∘ χ) ≤ parsimonyScore G leaf χ`
   and attainment of `parsimonyScore` and `dMP`.
2. Rooted-tree `treeDepth` and `treeParent` toolkit for any finite tree `G` with root `r`,
   giving a canonical bijection between `G.edgeFinset` and non-root vertices `v ≠ r`.
3. Monochromatic subgraph `monoGraph G f`, acyclic forest component-edge count
   `F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V`, giving
   `Nat.card (monoGraph G f).ConnectedComponent = edgeChanges G f + 1`, the lower bound
   `numStates χ ≤ parsimonyScore G leaf χ + 1`, the convexity identity
   `parsimonyScore G leaf χ + 1 = numStates χ`, and refinement of any optimal character
   into an optimal character convex on the lower-score tree.
4. Multiset substitution distance `subDist A B = (A - B).card`, triangle inequality,
   1-Lipschitzness of dropping the unique key-minimum element (`dropMin`), and a finite
   slot-reassignment lemma for `Fin k → ℕ`.
5. Spanning-tree merger inequality: for any finite tree `G`, character `χ` with
   `m = numStates χ ≥ 3`, and tree `H` on `image χ` rooted at `r`,
   `(m - 2) * parsimonyScore G leaf χ ≤ ∑ s ≠ r, parsimonyScore G leaf (mergeFn s ∘ χ)`,
   proved via a topological key order on `H`, trimmed multisets `M v = dropMin key (Raw v)`,
   and top-down slot assignment along `G`.
6. Contraction of convex monochromatic fibers on `T₁` into a quotient tree `H`, and
   pigeonhole contradiction on a state-minimal optimal convex character with `m ≥ d_MP + 2`.

Written by @brightburrow.
Builds-on: #112.
-/

namespace Bio.mp_distance_number_of_states

/-! ### Section 1: Elementary properties of `edgeChanges`, `parsimonyScore`, and `dMP` -/

private lemma edgeChanges_le_card_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    edgeChanges G f ≤ G.edgeFinset.card :=
  Finset.card_filter_le _ _

private lemma edgeChanges_comp_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (φ : ℕ → ℕ) :
    edgeChanges G (φ ∘ f) ≤ edgeChanges G f := by
  unfold edgeChanges
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  revert he
  refine Sym2.inductionOn e (fun u v he => ?_)
  simp only [Sym2.lift_mk, decide_eq_true_eq, Function.comp_apply] at he ⊢
  intro h
  exact he.2 (congrArg φ h)

private lemma exists_extension {V : Type} {n : ℕ} (leaf : Fin n ↪ V) (χ : Fin n → ℕ) :
    ∃ f : V → ℕ, IsExtension leaf χ f := by
  classical
  refine ⟨fun v => if h : ∃ x : Fin n, leaf x = v then χ h.choose else 0, fun x => ?_⟩
  have hx : ∃ y : Fin n, leaf y = leaf x := ⟨x, rfl⟩
  simp only [dif_pos hx]
  exact congrArg χ (leaf.injective hx.choose_spec)

private lemma parsimonyScore_le_of_isExtension {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V)
    (χ : Fin n → ℕ) (f : V → ℕ) (hf : IsExtension leaf χ f) :
    parsimonyScore G leaf χ ≤ edgeChanges G f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

private lemma exists_optimal_extension {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V) (χ : Fin n → ℕ) :
    ∃ f : V → ℕ, IsExtension leaf χ f ∧ edgeChanges G f = parsimonyScore G leaf χ := by
  obtain ⟨f₀, hf₀⟩ := exists_extension leaf χ
  have hne : ({c : ℕ | ∃ f : V → ℕ, IsExtension leaf χ f ∧ edgeChanges G f = c}).Nonempty :=
    ⟨edgeChanges G f₀, f₀, hf₀, rfl⟩
  exact Nat.sInf_mem hne

private lemma parsimonyScore_le_card_edges {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V) (χ : Fin n → ℕ) :
    parsimonyScore G leaf χ ≤ G.edgeFinset.card := by
  obtain ⟨f, _, hf⟩ := exists_optimal_extension G leaf χ
  rw [← hf]
  exact edgeChanges_le_card_edges G f

private lemma parsimonyScore_comp_le {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V)
    (χ : Fin n → ℕ) (φ : ℕ → ℕ) :
    parsimonyScore G leaf (φ ∘ χ) ≤ parsimonyScore G leaf χ := by
  obtain ⟨f, hfext, hfcard⟩ := exists_optimal_extension G leaf χ
  have hcomp : IsExtension leaf (φ ∘ χ) (φ ∘ f) := fun x => congrArg φ (hfext x)
  calc
    parsimonyScore G leaf (φ ∘ χ) ≤ edgeChanges G (φ ∘ f) :=
      parsimonyScore_le_of_isExtension G leaf (φ ∘ χ) (φ ∘ f) hcomp
    _ ≤ edgeChanges G f := edgeChanges_comp_le G f φ
    _ = parsimonyScore G leaf χ := hfcard

private lemma dMP_set_bddAbove {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ}
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂) :
    BddAbove {k : ℕ | ∃ χ : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) = k} := by
  refine ⟨max G₁.edgeFinset.card G₂.edgeFinset.card, ?_⟩
  rintro k ⟨χ, rfl⟩
  have h1 := parsimonyScore_le_card_edges G₁ leaf₁ χ
  have h2 := parsimonyScore_le_card_edges G₂ leaf₂ χ
  unfold Nat.dist
  omega

private lemma dist_le_dMP {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ}
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂)
    (χ : Fin n → ℕ) :
    Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) ≤
      dMP G₁ leaf₁ G₂ leaf₂ :=
  le_csSup (dMP_set_bddAbove G₁ leaf₁ G₂ leaf₂) ⟨χ, rfl⟩

private lemma exists_optimal_character {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ}
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂) :
    ∃ χ : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) =
        dMP G₁ leaf₁ G₂ leaf₂ := by
  have hne : ({k : ℕ | ∃ χ : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) = k}).Nonempty :=
    ⟨_, fun _ => 0, rfl⟩
  exact Nat.sSup_mem hne (dMP_set_bddAbove G₁ leaf₁ G₂ leaf₂)

private lemma dMP_comm {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ}
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂) :
    dMP G₁ leaf₁ G₂ leaf₂ = dMP G₂ leaf₂ G₁ leaf₁ := by
  unfold dMP
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Nat.dist_comm]

private lemma edgeChanges_const {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    edgeChanges G (fun _ => c) = 0 := by
  unfold edgeChanges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  refine Sym2.inductionOn e (fun u v => ?_)
  simp

private lemma parsimonyScore_const {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (leaf : Fin n ↪ V) (c : ℕ) :
    parsimonyScore G leaf (fun _ => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    parsimonyScore G leaf (fun _ => c) ≤ edgeChanges G (fun _ => c) :=
      parsimonyScore_le_of_isExtension G leaf (fun _ => c) (fun _ => c) (fun _ => rfl)
    _ = 0 := edgeChanges_const G c

private lemma isConvex_const {V : Type} {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph V) (hG : G.Connected) (leaf : Fin n ↪ V) (c : ℕ) :
    IsConvex G leaf (fun _ => c) := by
  refine ⟨fun _ => c, fun _ => rfl, ?_, ?_⟩
  · intro _
    exact Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨_, _, rfl⟩
    have : Nonempty {v : V | (fun _ : V => c) v = c} := ⟨⟨leaf ⟨0, hn⟩, rfl⟩⟩
    exact SimpleGraph.Connected.mk (fun ⟨u, _⟩ ⟨v, _⟩ => by
      obtain ⟨p⟩ := hG u v
      exact ⟨p.induce {w : V | (fun _ : V => c) w = c} (fun _ _ => rfl)⟩)

private lemma numStates_const {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    numStates (fun _ : Fin n => c) = 1 := by
  unfold numStates
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [Finset.image_const hne, Finset.card_singleton]

/-! ### Section 2: Rooted tree `treeDepth`, `treeParent`, and edge bijection -/

private noncomputable def treePath {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) :
    G.Walk v r :=
  (hG.existsUnique_path v r).choose

private lemma treePath_isPath {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) :
    (treePath hG r v).IsPath :=
  (hG.existsUnique_path v r).choose_spec.1

private lemma treePath_unique {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V)
    (p : G.Walk v r) (hp : p.IsPath) :
    p = treePath hG r v :=
  (hG.existsUnique_path v r).choose_spec.2 p hp

private noncomputable def treeDepth {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) : ℕ :=
  (treePath hG r v).length

private lemma treeDepth_root {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    treeDepth hG r r = 0 := by
  unfold treeDepth
  rw [← treePath_unique hG r r SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil]
  rfl

private lemma eq_root_of_treeDepth_eq_zero {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    (r v : V) (h : treeDepth hG r v = 0) : v = r :=
  SimpleGraph.Walk.eq_of_length_eq_zero h

private noncomputable def treeParent {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) : V :=
  (treePath hG r v).snd

private lemma treeParent_adj {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V)
    (hv : v ≠ r) : G.Adj v (treeParent hG r v) :=
  (treePath hG r v).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv)

private lemma treeDepth_parent_add_one {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (r v : V)
    (hv : v ≠ r) : treeDepth hG r (treeParent hG r v) + 1 = treeDepth hG r v := by
  have hnil : ¬(treePath hG r v).Nil := SimpleGraph.Walk.not_nil_of_ne hv
  have htail : (treePath hG r v).tail = treePath hG r (treePath hG r v).snd :=
    treePath_unique hG r (treePath hG r v).snd (treePath hG r v).tail (treePath_isPath hG r v).tail
  unfold treeDepth treeParent
  rw [← htail, SimpleGraph.Walk.length_tail_add_one hnil]

private lemma treeParent_eq_of_adj_of_depth_le {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    (r u v : V) (hadj : G.Adj u v) (hle : treeDepth hG r u ≤ treeDepth hG r v) :
    v ≠ r ∧ treeParent hG r v = u := by
  classical
  have hv : v ≠ r := by
    intro hvr
    rw [hvr, treeDepth_root] at hle
    have hu : u = r := eq_root_of_treeDepth_eq_zero hG r u (Nat.eq_zero_of_le_zero hle)
    exact hadj.ne (hu.trans hvr.symm)
  refine ⟨hv, ?_⟩
  have hcons_isPath : (SimpleGraph.Walk.cons hadj.symm (treePath hG r u)).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨treePath_isPath hG r u, fun hmem => ?_⟩
    have htake : (treePath hG r u).takeUntil v hmem = SimpleGraph.Walk.cons hadj .nil := by
      refine (hG.existsUnique_path u v).unique ((treePath_isPath hG r u).takeUntil hmem) ?_
      simp [hadj.ne]
    have hdrop : (treePath hG r u).dropUntil v hmem = treePath hG r v :=
      treePath_unique hG r v _ ((treePath_isPath hG r u).dropUntil hmem)
    have hlen := congrArg SimpleGraph.Walk.length ((treePath hG r u).take_spec hmem)
    rw [SimpleGraph.Walk.length_append, htake, hdrop] at hlen
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    unfold treeDepth at hle
    omega
  have heq : SimpleGraph.Walk.cons hadj.symm (treePath hG r u) = treePath hG r v :=
    treePath_unique hG r v _ hcons_isPath
  unfold treeParent
  simpa using (congrArg SimpleGraph.Walk.snd heq).symm

private lemma treeEdge_dichotomy {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    (r u v : V) (hadj : G.Adj u v) :
    (v ≠ r ∧ treeParent hG r v = u) ∨ (u ≠ r ∧ treeParent hG r u = v) := by
  by_cases hle : treeDepth hG r u ≤ treeDepth hG r v
  · exact Or.inl (treeParent_eq_of_adj_of_depth_le hG r u v hadj hle)
  · exact Or.inr (treeParent_eq_of_adj_of_depth_le hG r v u hadj.symm (Nat.le_of_not_ge hle))

private lemma sum_edgeFinset_eq_sum_nonroot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (r : V) (F : Sym2 V → ℕ) :
    ∑ e ∈ G.edgeFinset, F e =
      ∑ v ∈ Finset.univ.filter (fun v : V => v ≠ r), F s(v, treeParent hG r v) := by
  symm
  refine Finset.sum_bij (fun v _ => s(v, treeParent hG r v)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [SimpleGraph.mem_edgeFinset]
    exact treeParent_adj hG r v hv
  · intro u hu v hv heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · have hd1 := treeDepth_parent_add_one hG r u hu
      have hd2 := treeDepth_parent_add_one hG r v hv
      rw [h2] at hd1
      rw [← h1] at hd2
      omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    refine Sym2.inductionOn e (fun u v huv => ?_)
    rcases treeEdge_dichotomy hG r u v huv with ⟨hv, hpar⟩ | ⟨hu, hpar⟩
    · refine ⟨v, by simp [hv], ?_⟩
      rw [hpar, Sym2.eq_swap]
    · refine ⟨u, by simp [hu], ?_⟩
      rw [hpar]

private lemma edgeChanges_eq_sum_nonroot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (r : V) (f : V → ℕ) :
    edgeChanges G f =
      ∑ v ∈ Finset.univ.filter (fun v : V => v ≠ r),
        if f v ≠ f (treeParent hG r v) then 1 else 0 := by
  unfold edgeChanges
  rw [Finset.card_filter]
  rw [sum_edgeFinset_eq_sum_nonroot hG r]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [Sym2.lift_mk, decide_eq_true_eq]

/-! ### Section 3: Monochromatic subgraph, component count, convexity, and refinement -/

private def monoGraph {V : Type} (G : SimpleGraph V) (f : V → ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u = f v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma monoGraph_le {V : Type} (G : SimpleGraph V) (f : V → ℕ) :
    monoGraph G f ≤ G :=
  fun _ _ h => h.1

private lemma monoGraph_eq_of_reachable {V : Type} {G : SimpleGraph V} {f : V → ℕ}
    {u v : V} (h : (monoGraph G f).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

private noncomputable def compColor {V : Type} (G : SimpleGraph V) (f : V → ℕ)
    (c : (monoGraph G f).ConnectedComponent) : ℕ :=
  Quot.lift f (fun _ _ h => monoGraph_eq_of_reachable h) c

private lemma compColor_mk {V : Type} (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    compColor G f ((monoGraph G f).connectedComponentMk v) = f v :=
  rfl

private lemma isAcyclic_card_edgeFinset_add_card_cc {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V := by
  classical
  have htree : ∀ c : F.ConnectedComponent,
      (F.induce c.supp).edgeFinset.card + 1 = Fintype.card c.supp := fun c => by
    convert (hF.isTree_connectedComponent c).card_edgeFinset <;> rfl
  have hsum : ∑ c : F.ConnectedComponent, ((F.induce c.supp).edgeFinset.card + 1) =
      ∑ c : F.ConnectedComponent, Fintype.card c.supp :=
    Finset.sum_congr rfl (fun c _ => htree c)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  have hvcard : ∑ c : F.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨_, v⟩ => v.1
        invFun := fun v => ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
          cases hv
          rfl
        right_inv := fun _ => rfl }
  have hecard : ∑ c : F.ConnectedComponent, (F.induce c.supp).edgeFinset.card =
      F.edgeFinset.card := by
    let compEdges : F.ConnectedComponent → Finset (Sym2 V) :=
      fun c => F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = c)
    have hbij : ∀ c : F.ConnectedComponent,
        (F.induce c.supp).edgeFinset.card = (compEdges c).card := by
      intro c
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        revert he
        refine Sym2.inductionOn e (fun u v huv => ?_)
        simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk]
        refine ⟨huv, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact u.2
        · exact v.2
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        revert he
        refine Sym2.inductionOn e (fun u v he => ?_)
        have hu : u ∈ c.supp := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ c.supp := he.2 v (Sym2.mem_mk_right u v)
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact he.1
    calc
      ∑ c : F.ConnectedComponent, (F.induce c.supp).edgeFinset.card
          = ∑ c : F.ConnectedComponent, (compEdges c).card :=
            Finset.sum_congr rfl (fun c _ => hbij c)
      _ = (Finset.univ.biUnion compEdges).card := by
            symm
            refine Finset.card_biUnion (fun c₁ _ c₂ _ hne => ?_)
            change Disjoint (compEdges c₁) (compEdges c₂)
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            simp only [compEdges, Finset.mem_filter] at he₁ he₂
            revert he₁ he₂
            refine Sym2.inductionOn e (fun u v he₁ he₂ => ?_)
            have h1 := he₁.2 u (Sym2.mem_mk_left u v)
            have h2 := he₂.2 u (Sym2.mem_mk_left u v)
            exact hne (h1.symm.trans h2)
      _ = F.edgeFinset.card := by
            congr 1
            ext e
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compEdges, Finset.mem_filter]
            refine ⟨fun ⟨_, he, _⟩ => he, fun he => ?_⟩
            revert he
            refine Sym2.inductionOn e (fun u v he => ?_)
            refine ⟨F.connectedComponentMk u, he, fun w hw => ?_⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · rfl
            · rw [SimpleGraph.mem_edgeFinset] at he
              exact SimpleGraph.ConnectedComponent.eq.mpr he.symm.reachable
  rw [hvcard, hecard] at hsum
  exact hsum

private lemma card_mono_components_eq_edgeChanges_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (f : V → ℕ) :
    Nat.card (monoGraph G f).ConnectedComponent = edgeChanges G f + 1 := by
  classical
  have hM : (monoGraph G f).edgeFinset.card +
      Fintype.card (monoGraph G f).ConnectedComponent = Fintype.card V :=
    isAcyclic_card_edgeFinset_add_card_cc (monoGraph G f)
      (hG.isAcyclic.anti (monoGraph_le G f))
  have hGcard : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
  have hpart : (monoGraph G f).edgeFinset.card + edgeChanges G f = G.edgeFinset.card := by
    let p : Sym2 V → Bool := Sym2.lift ⟨fun u v => decide (f u ≠ f v), by
      intro u v; simp [ne_comm]⟩
    have hmono_eq : (monoGraph G f).edgeFinset = G.edgeFinset.filter (fun e => ¬(p e = true)) := by
      ext e
      refine Sym2.inductionOn e (fun u v => ?_)
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      simp [p, monoGraph]
    rw [hmono_eq]
    unfold edgeChanges
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => p e = true)
    simpa [p] using (add_comm _ _).trans hsplit
  rw [Nat.card_eq_fintype_card]
  omega

private lemma numStates_le_edgeChanges_add_one {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ) (hf : IsExtension leaf χ f) :
    numStates χ ≤ edgeChanges G f + 1 := by
  classical
  rw [← card_mono_components_eq_edgeChanges_add_one G hG f, Nat.card_eq_fintype_card]
  unfold numStates
  have hsub : Finset.univ.image χ ⊆ Finset.univ.image (compColor G f) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    refine Finset.mem_image.mpr ⟨(monoGraph G f).connectedComponentMk (leaf x), Finset.mem_univ _, ?_⟩
    rw [compColor_mk, hf x]
  calc
    (Finset.univ.image χ).card ≤ (Finset.univ.image (compColor G f)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (monoGraph G f).ConnectedComponent).card :=
      Finset.card_image_le
    _ = Fintype.card (monoGraph G f).ConnectedComponent := Finset.card_univ

private lemma numStates_le_parsimonyScore_add_one {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) :
    numStates χ ≤ parsimonyScore G leaf χ + 1 := by
  obtain ⟨f, hfext, hfcard⟩ := exists_optimal_extension G leaf χ
  rw [← hfcard]
  exact numStates_le_edgeChanges_add_one G hG leaf χ f hfext

private lemma edgeChanges_and_parsimonyScore_of_convex_witness {V : Type} [Fintype V]
    [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ)
    (hfext : IsExtension leaf χ f)
    (hfrange : ∀ v : V, f v ∈ Finset.univ.image χ)
    (hfconn : ∀ c ∈ Finset.univ.image χ, (G.induce {v : V | f v = c}).Connected) :
    edgeChanges G f + 1 = numStates χ ∧ parsimonyScore G leaf χ + 1 = numStates χ := by
  classical
  have hinj : Function.Injective (compColor G f) := by
    intro c₁ c₂ heq
    obtain ⟨u, hu⟩ := c₁.nonempty_supp
    obtain ⟨v, hv⟩ := c₂.nonempty_supp
    have hfu : f u = compColor G f c₁ := by
      rw [← compColor_mk G f u, hu]
    have hfv : f v = compColor G f c₁ := by
      rw [← compColor_mk G f v, hv, heq]
    have hmem : compColor G f c₁ ∈ Finset.univ.image χ := hfu ▸ hfrange u
    obtain ⟨p⟩ := (hfconn _ hmem) ⟨u, hfu⟩ ⟨v, hfv⟩
    have hreach : (monoGraph G f).Reachable u v := by
      have lift : ∀ {a b : {w : V | f w = compColor G f c₁}},
          (G.induce {w : V | f w = compColor G f c₁}).Walk a b →
          (monoGraph G f).Reachable a.1 b.1 := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj _ ih =>
          have hxy : (monoGraph G f).Adj x.1 y.1 := ⟨hadj, x.2.trans y.2.symm⟩
          exact hxy.reachable.trans ih
      exact lift p
    rw [← hu, ← hv]
    exact SimpleGraph.ConnectedComponent.eq.mpr hreach
  have hle_cc : Fintype.card (monoGraph G f).ConnectedComponent ≤ numStates χ := by
    unfold numStates
    have hsub : Finset.univ.image (compColor G f) ⊆ Finset.univ.image χ := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨K, _, rfl⟩
      obtain ⟨u, hu⟩ := K.nonempty_supp
      have hfu : compColor G f K = f u := by rw [← hu, compColor_mk]
      rw [hfu]
      exact hfrange u
    calc
      Fintype.card (monoGraph G f).ConnectedComponent
          = (Finset.univ : Finset (monoGraph G f).ConnectedComponent).card := Finset.card_univ.symm
      _ = (Finset.univ.image (compColor G f)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.image χ).card := Finset.card_le_card hsub
  rw [← Nat.card_eq_fintype_card, card_mono_components_eq_edgeChanges_add_one G hG f] at hle_cc
  have hge_ps := numStates_le_parsimonyScore_add_one G hG leaf χ
  have hps_le := parsimonyScore_le_of_isExtension G leaf χ f hfext
  omega

private lemma parsimonyScore_add_one_eq_numStates_of_isConvex {V : Type} [Fintype V]
    [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (hconv : IsConvex G leaf χ) :
    parsimonyScore G leaf χ + 1 = numStates χ := by
  obtain ⟨f, hfext, hfrange, hfconn⟩ := hconv
  exact (edgeChanges_and_parsimonyScore_of_convex_witness G hG leaf χ f hfext hfrange hfconn).2

private lemma exists_adj_crossing {V : Type} {G : SimpleGraph V} {P : V → Prop}
    {u v : V} (p : G.Walk u v) (hu : P u) (hv : ¬P v) :
    ∃ a b : V, G.Adj a b ∧ P a ∧ ¬P b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj tail ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hadj, hu, hb⟩

private lemma exists_leaf_in_monoComponent {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 1 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ)
    (hfext : IsExtension leaf χ f) (hfopt : edgeChanges G f = parsimonyScore G leaf χ)
    (K : (monoGraph G f).ConnectedComponent) :
    ∃ x : Fin n, (monoGraph G f).connectedComponentMk (leaf x) = K := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
  let x₀ : Fin n := ⟨0, hn⟩
  obtain ⟨p⟩ := hG.connected u₀ (leaf x₀)
  obtain ⟨u, v, huv, huK, hvK⟩ := exists_adj_crossing p hu₀ (hno x₀)
  have hfuv : f u ≠ f v := by
    intro heq
    have hmadj : (monoGraph G f).Adj u v := ⟨huv, heq⟩
    have hmk : (monoGraph G f).connectedComponentMk u = (monoGraph G f).connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr hmadj.reachable
    exact hvK (hmk.symm.trans huK)
  let f' : V → ℕ := fun w => if (monoGraph G f).connectedComponentMk w = K then f v else f w
  have hf'ext : IsExtension leaf χ f' := by
    intro x
    simp only [f', if_neg (hno x)]
    exact hfext x
  have hlt : edgeChanges G f' < edgeChanges G f := by
    unfold edgeChanges
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      revert he
      refine Sym2.inductionOn e (fun a b he => ?_)
      simp only [Sym2.lift_mk, decide_eq_true_eq, SimpleGraph.mem_edgeFinset] at he ⊢
      intro hab
      have hmk : (monoGraph G f).connectedComponentMk a = (monoGraph G f).connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (G := monoGraph G f) ⟨he.1, hab⟩)
      apply he.2
      simp only [f', hmk]
      split_ifs
      · rfl
      · exact hab
    · intro heq
      have hmem : s(u, v) ∈ G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => decide (f a ≠ f b), by
          intro a b; simp [ne_comm]⟩ e) := by
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        exact ⟨huv, hfuv⟩
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at hmem
      apply hmem.2
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at huK hvK
      simp only [f', if_pos huK, if_neg hvK]
  have hle := parsimonyScore_le_of_isExtension G leaf χ f' hf'ext
  omega

private lemma exists_optimal_convex_of_le {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ} (hn : 1 ≤ n)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (hG₁ : G₁.IsTree) (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (leaf₂ : Fin n ↪ V₂)
    (χ₀ : Fin n → ℕ)
    (hle : parsimonyScore G₁ leaf₁ χ₀ ≤ parsimonyScore G₂ leaf₂ χ₀)
    (hopt : Nat.dist (parsimonyScore G₁ leaf₁ χ₀) (parsimonyScore G₂ leaf₂ χ₀) =
      dMP G₁ leaf₁ G₂ leaf₂) :
    ∃ χ : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) =
        dMP G₁ leaf₁ G₂ leaf₂ ∧
      IsConvex G₁ leaf₁ χ ∧
      parsimonyScore G₁ leaf₁ χ ≤ parsimonyScore G₂ leaf₂ χ := by
  classical
  obtain ⟨f, hfext, hfopt⟩ := exists_optimal_extension G₁ leaf₁ χ₀
  let e : (monoGraph G₁ f).ConnectedComponent ≃
      Fin (Fintype.card (monoGraph G₁ f).ConnectedComponent) :=
    Fintype.equivFin _
  let f' : V₁ → ℕ := fun w => (e ((monoGraph G₁ f).connectedComponentMk w)).val
  let χ : Fin n → ℕ := fun x => f' (leaf₁ x)
  have hrange : ∀ w : V₁, f' w ∈ Finset.univ.image χ := by
    intro w
    obtain ⟨x, hx⟩ := exists_leaf_in_monoComponent hn G₁ hG₁ leaf₁ χ₀ f hfext hfopt
      ((monoGraph G₁ f).connectedComponentMk w)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
    simp only [χ, f', hx]
  have hconv : IsConvex G₁ leaf₁ χ := by
    refine ⟨f', fun _ => rfl, hrange, ?_⟩
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    have : Nonempty {w : V₁ | f' w = χ x} := ⟨⟨leaf₁ x, rfl⟩⟩
    refine SimpleGraph.Connected.mk (fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_)
    have hmk : (monoGraph G₁ f).connectedComponentMk u = (monoGraph G₁ f).connectedComponentMk v := by
      have h1 : f' u = f' v := hu.trans hv.symm
      exact e.injective (Fin.ext h1)
    have hreach : (monoGraph G₁ f).Reachable u v :=
      SimpleGraph.ConnectedComponent.eq.mp hmk
    obtain ⟨p⟩ := hreach
    have lift : ∀ {a b : V₁} (q : (monoGraph G₁ f).Walk a b) (ha : f' a = χ x) (hb : f' b = χ x),
        (G₁.induce {w : V₁ | f' w = χ x}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ c₁ hadj _ ih =>
        intro ha hc'
        have hmkab : (monoGraph G₁ f).connectedComponentMk a₁ =
            (monoGraph G₁ f).connectedComponentMk b₁ :=
          SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        have hb₁ : f' b₁ = χ x := by simpa [f', hmkab] using ha
        have hstep : (G₁.induce {w : V₁ | f' w = χ x}).Adj ⟨a₁, ha⟩ ⟨b₁, hb₁⟩ := hadj.1
        exact hstep.reachable.trans (ih hb₁ hc')
    exact lift p hu hv
  have hchanges : edgeChanges G₁ f' = edgeChanges G₁ f := by
    unfold edgeChanges
    congr 1
    ext ed
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hed => ?_)
    revert hed
    refine Sym2.inductionOn ed (fun u v huv => ?_)
    rw [SimpleGraph.mem_edgeFinset] at huv
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · intro hne heq
      apply hne
      have hmk : (monoGraph G₁ f).connectedComponentMk u = (monoGraph G₁ f).connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := monoGraph G₁ f) ⟨huv, heq⟩)
      simp [f', hmk]
    · intro hne heq
      apply hne
      have hmk : (monoGraph G₁ f).connectedComponentMk u = (monoGraph G₁ f).connectedComponentMk v :=
        e.injective (Fin.ext heq)
      exact monoGraph_eq_of_reachable (SimpleGraph.ConnectedComponent.eq.mp hmk)
  let φ : ℕ → ℕ := fun i =>
    if hi : i < Fintype.card (monoGraph G₁ f).ConnectedComponent then
      compColor G₁ f (e.symm ⟨i, hi⟩)
    else 0
  have hφ : φ ∘ χ = χ₀ := by
    funext x
    have hi : (e ((monoGraph G₁ f).connectedComponentMk (leaf₁ x))).val <
        Fintype.card (monoGraph G₁ f).ConnectedComponent := (e _).isLt
    simp only [Function.comp_apply, φ, χ, f', dif_pos hi, Fin.eta, Equiv.symm_apply_apply,
      compColor_mk]
    exact hfext x
  have h1le : parsimonyScore G₁ leaf₁ χ ≤ parsimonyScore G₁ leaf₁ χ₀ := by
    rw [← hfopt, ← hchanges]
    exact parsimonyScore_le_of_isExtension G₁ leaf₁ χ f' (fun _ => rfl)
  have h1ge : parsimonyScore G₁ leaf₁ χ₀ ≤ parsimonyScore G₁ leaf₁ χ := by
    rw [← hφ]
    exact parsimonyScore_comp_le G₁ leaf₁ χ φ
  have h2ge : parsimonyScore G₂ leaf₂ χ₀ ≤ parsimonyScore G₂ leaf₂ χ := by
    rw [← hφ]
    exact parsimonyScore_comp_le G₂ leaf₂ χ φ
  have hdle := dist_le_dMP G₁ leaf₁ G₂ leaf₂ χ
  have h1eq : parsimonyScore G₁ leaf₁ χ = parsimonyScore G₁ leaf₁ χ₀ := le_antisymm h1le h1ge
  refine ⟨χ, ?_, hconv, by omega⟩
  unfold Nat.dist at hopt hdle ⊢
  omega

/-! ### Section 4: Multiset substitution distance, `dropMin`, and slot reassignment -/

private lemma exists_min_by_key (key : ℕ → ℕ) (A : Multiset ℕ) (hA : A ≠ 0) :
    ∃ a ∈ A, ∀ b ∈ A, key a ≤ key b := by
  induction A using Multiset.induction_on with
  | empty => exact absurd rfl hA
  | cons a s ih =>
    by_cases hs : s = 0
    · subst hs
      refine ⟨a, Multiset.mem_cons_self a 0, fun b hb => ?_⟩
      rcases Multiset.mem_cons.mp hb with rfl | hb0
      · exact le_rfl
      · exact absurd hb0 (Multiset.notMem_zero b)
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases hle : key a ≤ key m
      · refine ⟨a, by simp, fun b hb => ?_⟩
        rcases Multiset.mem_cons.mp hb with rfl | hbs
        · exact le_rfl
        · exact hle.trans (hmin b hbs)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun b hb => ?_⟩
        rcases Multiset.mem_cons.mp hb with rfl | hbs
        · exact Nat.le_of_not_ge hle
        · exact hmin b hbs

private noncomputable def minElem (key : ℕ → ℕ) (A : Multiset ℕ) : ℕ :=
  @dite _ (∃ a ∈ A, ∀ b ∈ A, key a ≤ key b) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => 0)

private lemma minElem_mem (key : ℕ → ℕ) {A : Multiset ℕ} (hA : A ≠ 0) :
    minElem key A ∈ A := by
  have h := exists_min_by_key key A hA
  unfold minElem
  rw [dif_pos h]
  exact h.choose_spec.1

private lemma minElem_le (key : ℕ → ℕ) {A : Multiset ℕ} (hA : A ≠ 0) {b : ℕ} (hb : b ∈ A) :
    key (minElem key A) ≤ key b := by
  have h := exists_min_by_key key A hA
  unfold minElem
  rw [dif_pos h]
  exact h.choose_spec.2 b hb

private lemma minElem_eq_of_mem_of_le {key : ℕ → ℕ} (hkey : Function.Injective key)
    {A : Multiset ℕ} {a : ℕ} (ha : a ∈ A) (hle : ∀ b ∈ A, key a ≤ key b) :
    minElem key A = a := by
  have hA : A ≠ 0 := fun h0 => by rw [h0] at ha; exact Multiset.notMem_zero a ha
  exact hkey (le_antisymm (minElem_le key hA ha) (hle _ (minElem_mem key hA)))

private noncomputable def dropMin (key : ℕ → ℕ) (A : Multiset ℕ) : Multiset ℕ :=
  A.erase (minElem key A)

private lemma card_dropMin_add_one (key : ℕ → ℕ) {A : Multiset ℕ} (hA : A ≠ 0) :
    (dropMin key A).card + 1 = A.card :=
  Multiset.card_erase_add_one (minElem_mem key hA)

private def subDist (A B : Multiset ℕ) : ℕ :=
  (A - B).card

private lemma subDist_self (A : Multiset ℕ) : subDist A A = 0 := by
  simp [subDist]

private lemma subDist_triangle (A B C : Multiset ℕ) :
    subDist A C ≤ subDist A B + subDist B C := by
  unfold subDist
  rw [← Multiset.card_add]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro x
  simp only [Multiset.count_sub, Multiset.count_add]
  omega

private lemma subDist_comm_of_card_eq {A B : Multiset ℕ} (hcard : A.card = B.card) :
    subDist A B = subDist B A := by
  unfold subDist
  have h1 := congrArg Multiset.card (Multiset.sub_add_inter A B)
  have h2 := congrArg Multiset.card (Multiset.sub_add_inter B A)
  rw [Multiset.card_add] at h1 h2
  rw [Multiset.inter_comm] at h2
  omega

private lemma eq_of_subDist_eq_zero {A B : Multiset ℕ} (hcard : A.card = B.card)
    (h0 : subDist A B = 0) : A = B := by
  unfold subDist at h0
  rw [Multiset.card_eq_zero] at h0
  have hle : A ≤ B := by
    rw [Multiset.le_iff_count]
    intro x
    have hx := congrArg (Multiset.count x) h0
    simp only [Multiset.count_sub, Multiset.count_zero] at hx
    omega
  exact Multiset.eq_of_le_of_card_le hle (le_of_eq hcard.symm)

private lemma subDist_cons_cons_le_one (x y : ℕ) (U : Multiset ℕ) :
    subDist (x ::ₘ U) (y ::ₘ U) ≤ 1 := by
  unfold subDist
  have hle : (x ::ₘ U) - (y ::ₘ U) ≤ {x} := by
    rw [Multiset.le_iff_count]
    intro z
    simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> omega
  calc
    ((x ::ₘ U) - (y ::ₘ U)).card ≤ ({x} : Multiset ℕ).card := Multiset.card_le_card hle
    _ = 1 := Multiset.card_singleton x

private lemma subDist_dropMin_step {key : ℕ → ℕ} (hkey : Function.Injective key)
    (x y : ℕ) (U : Multiset ℕ) :
    subDist (dropMin key (x ::ₘ U)) (dropMin key (y ::ₘ U)) ≤ 1 := by
  let A := x ::ₘ U
  let B := y ::ₘ U
  have hA : A ≠ 0 := Multiset.cons_ne_zero
  have hB : B ≠ 0 := Multiset.cons_ne_zero
  let mA := minElem key A
  let mB := minElem key B
  by_cases hmAx : mA = x
  · have hdropA : dropMin key A = U := by
      simp [dropMin, A, mA, hmAx]
    by_cases hmBy : mB = y
    · have hdropB : dropMin key B = U := by
        simp [dropMin, B, mB, hmBy]
      rw [hdropA, hdropB, subDist_self]
      omega
    · have hmBU : mB ∈ U := by
        have hm := minElem_mem key hB
        rcases Multiset.mem_cons.mp hm with h | h
        · exact absurd h hmBy
        · exact h
      have hdropB : dropMin key B = y ::ₘ U.erase mB := by
        unfold dropMin
        change (y ::ₘ U).erase mB = y ::ₘ U.erase mB
        rw [Multiset.erase_cons_tail _ (Ne.symm hmBy)]
      rw [hdropA, hdropB]
      have hU : mB ::ₘ U.erase mB = U := Multiset.cons_erase hmBU
      have h1 := subDist_cons_cons_le_one mB y (U.erase mB)
      rwa [hU] at h1
  · have hmAU : mA ∈ U := by
      have hm := minElem_mem key hA
      rcases Multiset.mem_cons.mp hm with h | h
      · exact absurd h hmAx
      · exact h
    have hdropA : dropMin key A = x ::ₘ U.erase mA := by
      unfold dropMin
      change (x ::ₘ U).erase mA = x ::ₘ U.erase mA
      rw [Multiset.erase_cons_tail _ (Ne.symm hmAx)]
    by_cases hle : key mA ≤ key y
    · have hmBeq : mB = mA := by
        refine minElem_eq_of_mem_of_le hkey (Multiset.mem_cons_of_mem hmAU) (fun b hb => ?_)
        rcases Multiset.mem_cons.mp hb with rfl | hbU
        · exact hle
        · exact minElem_le key hA (Multiset.mem_cons_of_mem hbU)
      by_cases hmAy : mA = y
      · have hdropB : dropMin key B = U := by simp [dropMin, B, mB, hmBeq, hmAy]
        rw [hdropA, hdropB]
        have hU : mA ::ₘ U.erase mA = U := Multiset.cons_erase hmAU
        have h1 := subDist_cons_cons_le_one x mA (U.erase mA)
        rwa [hU] at h1
      · have hdropB : dropMin key B = y ::ₘ U.erase mA := by
          unfold dropMin
          change (y ::ₘ U).erase mB = y ::ₘ U.erase mA
          rw [hmBeq, Multiset.erase_cons_tail _ (Ne.symm hmAy)]
        rw [hdropA, hdropB]
        exact subDist_cons_cons_le_one x y (U.erase mA)
    · have hmBeq : mB = y := by
        refine minElem_eq_of_mem_of_le hkey (Multiset.mem_cons_self y U) (fun b hb => ?_)
        rcases Multiset.mem_cons.mp hb with rfl | hbU
        · exact le_rfl
        · exact (Nat.le_of_lt (Nat.lt_of_not_ge hle)).trans
            (minElem_le key hA (Multiset.mem_cons_of_mem hbU))
      have hdropB : dropMin key B = U := by
        simp [dropMin, B, mB, hmBeq]
      rw [hdropA, hdropB]
      have hU : mA ::ₘ U.erase mA = U := Multiset.cons_erase hmAU
      have h1 := subDist_cons_cons_le_one x mA (U.erase mA)
      rwa [hU] at h1

private lemma subDist_replace_step {A B : Multiset ℕ} {x y : ℕ}
    (hx : x ∈ A - B) (hy : y ∈ B - A) :
    subDist (y ::ₘ A.erase x) B + 1 = subDist A B := by
  have hxA : B.count x < A.count x := by
    have := Multiset.count_pos.mpr hx
    rw [Multiset.count_sub] at this
    omega
  have hyB : A.count y < B.count y := by
    have := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at this
    omega
  have hxy : x ≠ y := by
    rintro rfl
    omega
  have hsub : (y ::ₘ A.erase x) - B = (A - B).erase x := by
    ext z
    by_cases hzx : z = x
    · subst hzx
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_erase_self,
        if_neg hxy]
      omega
    · by_cases hzy : z = y
      · subst hzy
        simp only [Multiset.count_sub, Multiset.count_cons,
          Multiset.count_erase_of_ne (Ne.symm hxy), ite_true]
        omega
      · simp only [Multiset.count_sub, Multiset.count_cons,
          Multiset.count_erase_of_ne hzx, if_neg hzy, add_zero]
  unfold subDist
  rw [hsub, Multiset.card_erase_add_one hx]

private lemma subDist_dropMin_le {key : ℕ → ℕ} (hkey : Function.Injective key) :
    ∀ (d : ℕ) (A B : Multiset ℕ), A.card = B.card → subDist A B = d →
      subDist (dropMin key A) (dropMin key B) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro A B hcard h0
    rw [eq_of_subDist_eq_zero hcard h0, subDist_self]
  | succ d ih =>
    intro A B hcard hd
    have hAB_pos : 0 < (A - B).card := by unfold subDist at hd; omega
    have hBA_pos : 0 < (B - A).card := by
      have := subDist_comm_of_card_eq hcard
      unfold subDist at this hd
      omega
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hAB_pos
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hBA_pos
    have hxA : x ∈ A := Multiset.mem_of_le (Multiset.sub_le_self A B) hx
    let U := A.erase x
    have hAeq : A = x ::ₘ U := (Multiset.cons_erase hxA).symm
    let M := y ::ₘ U
    have hMcard : M.card = B.card := by
      rw [← hcard, hAeq]
      simp [M]
    have hMd : subDist M B = d := by
      have hstep := subDist_replace_step hx hy
      dsimp only [M, U]
      omega
    have h1 : subDist (dropMin key A) (dropMin key M) ≤ 1 := by
      rw [hAeq]
      exact subDist_dropMin_step hkey x y U
    have h2 : subDist (dropMin key M) (dropMin key B) ≤ d := ih M B hMcard hMd
    exact (subDist_triangle (dropMin key A) (dropMin key M) (dropMin key B)).trans (by omega)

private lemma subDist_map_le {ι : Type} [DecidableEq ι] (I : Finset ι) (g h : ι → ℕ) :
    subDist (I.val.map g) (I.val.map h) ≤ (I.filter (fun i => g i ≠ h i)).card := by
  let Ieq := I.filter (fun i => g i = h i)
  let Ine := I.filter (fun i => g i ≠ h i)
  have hdisj : Disjoint Ieq Ine := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Ieq, Ine, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion : Ieq ∪ Ine = I := by
    ext i
    simp only [Ieq, Ine, Finset.mem_union, Finset.mem_filter]
    tauto
  have hval : I.val = Ieq.val + Ine.val := by
    rw [← hunion, ← Finset.disjUnion_eq_union Ieq Ine hdisj]
    rfl
  have heq_map : Ieq.val.map g = Ieq.val.map h := by
    refine Multiset.map_congr rfl (fun i hi => ?_)
    have : i ∈ Ieq := Finset.mem_def.mpr hi
    simp only [Ieq, Finset.mem_filter] at this
    exact this.2
  have hcancel : (Ieq.val.map h + Ine.val.map g) - (Ieq.val.map h + Ine.val.map h) =
      Ine.val.map g - Ine.val.map h := by
    ext z
    simp only [Multiset.count_sub, Multiset.count_add]
    omega
  unfold subDist
  rw [hval, Multiset.map_add, Multiset.map_add, heq_map, hcancel]
  calc
    (Ine.val.map g - Ine.val.map h).card ≤ (Ine.val.map g).card :=
      Multiset.card_le_card (Multiset.sub_le_self _ _)
    _ = Ine.card := by simp

private lemma exists_fin_map_eq (k : ℕ) (B : Multiset ℕ) (hB : B.card = k) :
    ∃ g : Fin k → ℕ, Finset.univ.val.map g = B := by
  let l := B.toList
  have hl : l.length = k := by simp [l, hB]
  let g : Fin k → ℕ := fun i => l.get ⟨i.1, hl.symm ▸ i.2⟩
  refine ⟨g, ?_⟩
  have hlist : List.ofFn g = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp [g]
  calc
    Finset.univ.val.map g = ((List.finRange k).map g : Multiset ℕ) := by
      congr 1
    _ = (List.ofFn g : Multiset ℕ) := by
      rw [List.ofFn_eq_map]
    _ = (l : Multiset ℕ) := by rw [hlist]
    _ = B := Multiset.coe_toList B

private lemma map_update_fin {k : ℕ} (g : Fin k → ℕ) (i₀ : Fin k) (y : ℕ) :
    Finset.univ.val.map (Function.update g i₀ y) =
      y ::ₘ (Finset.univ.val.map g).erase (g i₀) := by
  have huniv : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
    (Finset.insert_erase (Finset.mem_univ i₀)).symm
  have hval : (Finset.univ : Finset (Fin k)).val =
      i₀ ::ₘ (Finset.univ.erase i₀).val := by
    conv_lhs => rw [huniv]
    exact Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _)
  have hcongr : (Finset.univ.erase i₀).val.map (Function.update g i₀ y) =
      (Finset.univ.erase i₀).val.map g := by
    refine Multiset.map_congr rfl (fun i hi => ?_)
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_def.mpr hi)).1
    exact Function.update_of_ne hne y g
  conv_lhs => rw [hval, Multiset.map_cons, Function.update_self, hcongr]
  conv_rhs => rw [hval, Multiset.map_cons, Multiset.erase_cons_head]

private lemma exists_slot_step {k : ℕ} :
    ∀ (d : ℕ) (g : Fin k → ℕ) (B : Multiset ℕ),
      B.card = k → subDist (Finset.univ.val.map g) B = d →
      ∃ h : Fin k → ℕ,
        Finset.univ.val.map h = B ∧
        (Finset.univ.filter (fun i : Fin k => g i ≠ h i)).card ≤ d := by
  intro d
  induction d with
  | zero =>
    intro g B hB h0
    have hcard : (Finset.univ.val.map g).card = B.card := by simp [hB]
    refine ⟨g, eq_of_subDist_eq_zero hcard h0, ?_⟩
    simp
  | succ d ih =>
    intro g B hB hd
    let A := Finset.univ.val.map g
    have hcard : A.card = B.card := by simp [A, hB]
    have hAB_pos : 0 < (A - B).card := by
      change (A - B).card = d + 1 at hd
      omega
    have hBA_pos : 0 < (B - A).card := by
      have hcomm := subDist_comm_of_card_eq hcard
      change (A - B).card = (B - A).card at hcomm
      omega
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hAB_pos
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hBA_pos
    have hxA : x ∈ A := Multiset.mem_of_le (Multiset.sub_le_self A B) hx
    rcases Multiset.mem_map.mp hxA with ⟨i₀, _, hi₀⟩
    let g' := Function.update g i₀ y
    have hmap' : Finset.univ.val.map g' = y ::ₘ A.erase x := by
      rw [← hi₀]
      exact map_update_fin g i₀ y
    have hsub' : subDist (Finset.univ.val.map g') B = d := by
      rw [hmap']
      have hstep := subDist_replace_step hx hy
      change subDist (y ::ₘ A.erase x) B = d
      change subDist A B = d + 1 at hd
      omega
    obtain ⟨h, hhmap, hhcard⟩ := ih g' B hB hsub'
    refine ⟨h, hhmap, ?_⟩
    have hsub_fin : Finset.univ.filter (fun i : Fin k => g i ≠ h i) ⊆
        insert i₀ (Finset.univ.filter (fun i : Fin k => g' i ≠ h i)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
      by_cases hii₀ : i = i₀
      · exact Or.inl hii₀
      · right
        simpa [g', Function.update_of_ne hii₀] using hi
    calc
      (Finset.univ.filter (fun i : Fin k => g i ≠ h i)).card
          ≤ (insert i₀ (Finset.univ.filter (fun i : Fin k => g' i ≠ h i))).card :=
            Finset.card_le_card hsub_fin
      _ ≤ (Finset.univ.filter (fun i : Fin k => g' i ≠ h i)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ d + 1 := Nat.add_le_add_right hhcard 1

/-! ### Section 5: Spanning-tree merger inequality -/

private noncomputable def mergeFn {S : Finset ℕ} {H : SimpleGraph S} (hH : H.IsTree)
    (r s : S) : ℕ → ℕ :=
  fun x => if x = s.val then (treeParent hH r s).val else x

private lemma spanning_tree_merger_ineq {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (leaf : Fin n ↪ V)
    (χ : Fin n → ℕ) (hm : 3 ≤ numStates χ)
    (H : SimpleGraph (Finset.univ.image χ)) (hH : H.IsTree)
    (r : (Finset.univ.image χ)) :
    (numStates χ - 2) * parsimonyScore G leaf χ ≤
      ∑ s ∈ Finset.univ.filter (fun s : Finset.univ.image χ => s ≠ r),
        parsimonyScore G leaf (mergeFn hH r s ∘ χ) := by
  classical
  let S := Finset.univ.image χ
  let m := S.card
  have hmS : 3 ≤ m := hm
  have hmcard : Fintype.card S = m := Fintype.card_coe S
  let idx : S ≃ Fin m := (Fintype.equivFin S).trans (finCongr hmcard)
  let ord : S → ℕ := fun s => treeDepth hH r s * m + (idx s).val
  have hord_inj : Function.Injective ord := by
    intro s₁ s₂ heq
    have hlt₁ : (idx s₁).val < m := (idx s₁).isLt
    have hlt₂ : (idx s₂).val < m := (idx s₂).isLt
    have hmod : (idx s₁).val = (idx s₂).val := by
      have h1 := congrArg (· % m) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at h1
      exact h1
    exact idx.injective (Fin.ext hmod)
  have hord_parent_lt : ∀ s : S, s ≠ r → ord (treeParent hH r s) < ord s := by
    intro s hs
    have hd := treeDepth_parent_add_one hH r s hs
    have hlt₁ : (idx (treeParent hH r s)).val < m := (idx _).isLt
    have hlt₂ : (idx s).val < m := (idx s).isLt
    simp only [ord]
    rw [← hd]
    nlinarith
  let Mbound : ℕ := Finset.univ.sup ord + 1
  have hord_lt_bound : ∀ s : S, ord s < Mbound := fun s =>
    Nat.lt_succ_of_le (Finset.le_sup (f := ord) (Finset.mem_univ s))
  let key : ℕ → ℕ := fun x => if hx : x ∈ S then ord ⟨x, hx⟩ else Mbound + x
  have hkey_inj : Function.Injective key := by
    intro x y heq
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [key, dif_pos hx, dif_pos hy] at heq
      exact congrArg Subtype.val (hord_inj heq)
    · simp only [key, dif_pos hx, dif_neg hy] at heq
      have hlt := hord_lt_bound ⟨x, hx⟩
      omega
    · simp only [key, dif_neg hx, dif_pos hy] at heq
      have hlt := hord_lt_bound ⟨y, hy⟩
      omega
    · simp only [key, dif_neg hx, dif_neg hy] at heq
      omega
  have hkey_parent_lt : ∀ s : S, s ≠ r → key (treeParent hH r s).val < key s.val := by
    intro s hs
    have h1 : (treeParent hH r s).val ∈ S := (treeParent hH r s).2
    have h2 : s.val ∈ S := s.2
    simp only [key, dif_pos h1, dif_pos h2]
    exact hord_parent_lt s hs
  let fOpt : S → (V → ℕ) := fun s => (exists_optimal_extension G leaf (mergeFn hH r s ∘ χ)).choose
  have hfOpt_ext : ∀ s : S, IsExtension leaf (mergeFn hH r s ∘ χ) (fOpt s) :=
    fun s => (exists_optimal_extension G leaf (mergeFn hH r s ∘ χ)).choose_spec.1
  have hfOpt_card : ∀ s : S, edgeChanges G (fOpt s) = parsimonyScore G leaf (mergeFn hH r s ∘ χ) :=
    fun s => (exists_optimal_extension G leaf (mergeFn hH r s ∘ χ)).choose_spec.2
  let I : Finset S := Finset.univ.filter (fun s : S => s ≠ r)
  have hI_card : I.card = m - 1 := by
    have hIeq : I = Finset.univ.erase r := by
      ext s
      simp [I]
    rw [hIeq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hmcard]
  let Raw : V → Multiset ℕ := fun v => I.val.map (fun s => fOpt s v)
  have hRaw_card : ∀ v : V, (Raw v).card = m - 1 := by
    intro v
    simp [Raw, hI_card]
  have hRaw_ne : ∀ v : V, Raw v ≠ 0 := by
    intro v h0
    have := hRaw_card v
    rw [h0, Multiset.card_zero] at this
    omega
  let M : V → Multiset ℕ := fun v => dropMin key (Raw v)
  have hM_card : ∀ v : V, (M v).card = m - 2 := by
    intro v
    have h1 : (M v).card + 1 = (Raw v).card := card_dropMin_add_one key (hRaw_ne v)
    have h2 := hRaw_card v
    omega
  have hM_leaf : ∀ x : Fin n, M (leaf x) = Multiset.replicate (m - 2) (χ x) := by
    intro x
    let c := χ x
    have hcS : c ∈ S := Finset.mem_image_of_mem χ (Finset.mem_univ x)
    let s₀ : S := ⟨c, hcS⟩
    by_cases hs₀ : s₀ = r
    · have hRaw_eq : Raw (leaf x) = Multiset.replicate (m - 1) c := by
        have hconst : ∀ s ∈ I.val, fOpt s (leaf x) = c := by
          intro s hs
          have hsne : s ≠ r := (Finset.mem_filter.mp (Finset.mem_def.mpr hs)).2
          have hne_val : c ≠ s.val := by
            intro heq
            apply hsne
            rw [← hs₀]
            exact Subtype.ext heq.symm
          rw [hfOpt_ext s x]
          simp [mergeFn, c, hne_val]
        calc
          Raw (leaf x) = I.val.map (fun _ => c) := Multiset.map_congr rfl hconst
          _ = Multiset.replicate I.val.card c := Multiset.map_const' _ _
          _ = Multiset.replicate (m - 1) c := by simp [hI_card]
      have hmin : minElem key (Raw (leaf x)) = c := by
        rw [hRaw_eq]
        refine minElem_eq_of_mem_of_le hkey_inj ?_ ?_
        · rw [Multiset.mem_replicate]
          exact ⟨by omega, rfl⟩
        · intro b hb
          rw [(Multiset.mem_replicate.mp hb).2]
      have hrep : Multiset.replicate (m - 1) c = c ::ₘ Multiset.replicate (m - 2) c := by
        have hsub : m - 1 = (m - 2) + 1 := by omega
        rw [hsub, Multiset.replicate_succ]
      change (Raw (leaf x)).erase (minElem key (Raw (leaf x))) = Multiset.replicate (m - 2) c
      rw [hmin, hRaw_eq, hrep, Multiset.erase_cons_head]
    · have hs₀I : s₀ ∈ I := by simp [I, hs₀]
      have hI_val : I.val = s₀ ::ₘ (I.erase s₀).val := by
        conv_lhs => rw [← Finset.insert_erase hs₀I]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase s₀ I)
      let p := (treeParent hH r s₀).val
      have hfs₀ : fOpt s₀ (leaf x) = p := by
        rw [hfOpt_ext s₀ x]
        simp [mergeFn, s₀, c, p]
      have hfother : ∀ s ∈ (I.erase s₀).val, fOpt s (leaf x) = c := by
        intro s hs
        have hne : s ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_def.mpr hs)).1
        have hne_val : c ≠ s.val := fun heq => hne (Subtype.ext heq.symm)
        rw [hfOpt_ext s x]
        simp [mergeFn, c, hne_val]
      have herase_card : (I.erase s₀).card = m - 2 := by
        rw [Finset.card_erase_of_mem hs₀I, hI_card]
        omega
      have hRaw_eq : Raw (leaf x) = p ::ₘ Multiset.replicate (m - 2) c := by
        unfold Raw
        rw [hI_val, Multiset.map_cons, hfs₀]
        congr 1
        calc
          (I.erase s₀).val.map (fun s => fOpt s (leaf x))
              = (I.erase s₀).val.map (fun _ => c) := Multiset.map_congr rfl hfother
          _ = Multiset.replicate (I.erase s₀).val.card c := Multiset.map_const' _ _
          _ = Multiset.replicate (m - 2) c := by rw [← Finset.card_def, herase_card]
      have hmin : minElem key (Raw (leaf x)) = p := by
        rw [hRaw_eq]
        refine minElem_eq_of_mem_of_le hkey_inj (Multiset.mem_cons_self _ _) (fun b hb => ?_)
        rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · rw [(Multiset.mem_replicate.mp hb').2]
          exact le_of_lt (hkey_parent_lt s₀ hs₀)
      change (Raw (leaf x)).erase (minElem key (Raw (leaf x))) = Multiset.replicate (m - 2) c
      rw [hmin, hRaw_eq, Multiset.erase_cons_head]
  let v₀ : V := hG.connected.nonempty.some
  have hslots_by_depth : ∀ d : ℕ, ∃ slot : V → Fin (m - 2) → ℕ,
      (∀ v : V, treeDepth hG v₀ v ≤ d → Finset.univ.val.map (slot v) = M v) ∧
      (∀ v : V, v ≠ v₀ → treeDepth hG v₀ v ≤ d →
        (Finset.univ.filter (fun i : Fin (m - 2) =>
          slot v i ≠ slot (treeParent hG v₀ v) i)).card ≤
          subDist (M v) (M (treeParent hG v₀ v))) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨g₀, hg₀⟩ := exists_fin_map_eq (m - 2) (M v₀) (hM_card v₀)
      refine ⟨fun _ => g₀, ?_, ?_⟩
      · intro v hv
        have heq : v = v₀ := eq_root_of_treeDepth_eq_zero hG v₀ v (Nat.eq_zero_of_le_zero hv)
        subst heq
        exact hg₀
      · intro v hv hle
        exact absurd (eq_root_of_treeDepth_eq_zero hG v₀ v (Nat.eq_zero_of_le_zero hle)) hv
    | succ d ih =>
      obtain ⟨slot_d, hmap_d, hstep_d⟩ := ih
      have hchoice : ∀ v : V, treeDepth hG v₀ v = d + 1 →
          ∃ h : Fin (m - 2) → ℕ,
            Finset.univ.val.map h = M v ∧
            (Finset.univ.filter (fun i : Fin (m - 2) =>
              h i ≠ slot_d (treeParent hG v₀ v) i)).card ≤
              subDist (M v) (M (treeParent hG v₀ v)) := by
        intro v hv
        have hvne : v ≠ v₀ := by
          rintro rfl
          rw [treeDepth_root] at hv
          omega
        have hpar_depth : treeDepth hG v₀ (treeParent hG v₀ v) ≤ d := by
          have := treeDepth_parent_add_one hG v₀ v hvne
          omega
        have hpar_map := hmap_d (treeParent hG v₀ v) hpar_depth
        obtain ⟨h, hhmap, hhcard⟩ :=
          exists_slot_step (subDist (Finset.univ.val.map (slot_d (treeParent hG v₀ v))) (M v))
            (slot_d (treeParent hG v₀ v)) (M v) (hM_card v) rfl
        refine ⟨h, hhmap, ?_⟩
        rw [hpar_map, subDist_comm_of_card_eq ((hM_card _).trans (hM_card _).symm)] at hhcard
        convert hhcard using 2
        ext i
        simp [ne_comm]
      let slot' : V → Fin (m - 2) → ℕ :=
        fun v => if hv : treeDepth hG v₀ v = d + 1 then (hchoice v hv).choose else slot_d v
      refine ⟨slot', ?_, ?_⟩
      · intro v hv
        by_cases heq : treeDepth hG v₀ v = d + 1
        · simp only [slot', dif_pos heq]
          exact (hchoice v heq).choose_spec.1
        · simp only [slot', dif_neg heq]
          exact hmap_d v (by omega)
      · intro v hvne hvle
        have hpar_depth : treeDepth hG v₀ (treeParent hG v₀ v) ≤ d := by
          have := treeDepth_parent_add_one hG v₀ v hvne
          omega
        have hpar_ne : treeDepth hG v₀ (treeParent hG v₀ v) ≠ d + 1 := by omega
        have hslot_par : slot' (treeParent hG v₀ v) = slot_d (treeParent hG v₀ v) := by
          simp only [slot', dif_neg hpar_ne]
        by_cases heq : treeDepth hG v₀ v = d + 1
        · simp only [slot', dif_pos heq, hslot_par]
          exact (hchoice v heq).choose_spec.2
        · simp only [slot', dif_neg heq, hslot_par]
          exact hstep_d v hvne (by omega)
  let D := Finset.univ.sup (treeDepth hG v₀)
  obtain ⟨slot, hslot_map, hslot_step⟩ := hslots_by_depth D
  have hdepth_le : ∀ v : V, treeDepth hG v₀ v ≤ D := fun v =>
    Finset.le_sup (f := treeDepth hG v₀) (Finset.mem_univ v)
  have hslot_ext : ∀ i : Fin (m - 2), IsExtension leaf χ (fun v => slot v i) := by
    intro i x
    have hmem : slot (leaf x) i ∈ Finset.univ.val.map (slot (leaf x)) :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hslot_map (leaf x) (hdepth_le (leaf x)), hM_leaf x, Multiset.mem_replicate] at hmem
    exact hmem.2
  have hleft : (m - 2) * parsimonyScore G leaf χ ≤
      ∑ i : Fin (m - 2), edgeChanges G (fun v => slot v i) := by
    calc
      (m - 2) * parsimonyScore G leaf χ
          = ∑ _i : Fin (m - 2), parsimonyScore G leaf χ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin (m - 2), edgeChanges G (fun v => slot v i) :=
            Finset.sum_le_sum (fun i _ =>
              parsimonyScore_le_of_isExtension G leaf χ (fun v => slot v i) (hslot_ext i))
  let NV : Finset V := Finset.univ.filter (fun v : V => v ≠ v₀)
  have hmid : ∑ i : Fin (m - 2), edgeChanges G (fun v => slot v i) ≤
      ∑ v ∈ NV, subDist (M v) (M (treeParent hG v₀ v)) := by
    calc
      ∑ i : Fin (m - 2), edgeChanges G (fun v => slot v i)
          = ∑ i : Fin (m - 2), ∑ v ∈ NV,
              if slot v i ≠ slot (treeParent hG v₀ v) i then 1 else 0 :=
            Finset.sum_congr rfl (fun i _ => edgeChanges_eq_sum_nonroot hG v₀ (fun v => slot v i))
      _ = ∑ v ∈ NV, ∑ i : Fin (m - 2),
              if slot v i ≠ slot (treeParent hG v₀ v) i then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ NV, (Finset.univ.filter (fun i : Fin (m - 2) =>
              slot v i ≠ slot (treeParent hG v₀ v) i)).card :=
            Finset.sum_congr rfl (fun v _ => (Finset.card_filter _ _).symm)
      _ ≤ ∑ v ∈ NV, subDist (M v) (M (treeParent hG v₀ v)) :=
            Finset.sum_le_sum (fun v hv =>
              hslot_step v (Finset.mem_filter.mp hv).2 (hdepth_le v))
  have hright : ∑ v ∈ NV, subDist (M v) (M (treeParent hG v₀ v)) ≤
      ∑ s ∈ I, parsimonyScore G leaf (mergeFn hH r s ∘ χ) := by
    calc
      ∑ v ∈ NV, subDist (M v) (M (treeParent hG v₀ v))
          ≤ ∑ v ∈ NV, subDist (Raw v) (Raw (treeParent hG v₀ v)) :=
            Finset.sum_le_sum (fun v _ =>
              subDist_dropMin_le hkey_inj _ (Raw v) (Raw (treeParent hG v₀ v))
                ((hRaw_card v).trans (hRaw_card _).symm) rfl)
      _ ≤ ∑ v ∈ NV, (I.filter (fun s => fOpt s v ≠ fOpt s (treeParent hG v₀ v))).card :=
            Finset.sum_le_sum (fun v _ =>
              subDist_map_le I (fun s => fOpt s v) (fun s => fOpt s (treeParent hG v₀ v)))
      _ = ∑ v ∈ NV, ∑ s ∈ I,
              if fOpt s v ≠ fOpt s (treeParent hG v₀ v) then 1 else 0 :=
            Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
      _ = ∑ s ∈ I, ∑ v ∈ NV,
              if fOpt s v ≠ fOpt s (treeParent hG v₀ v) then 1 else 0 := Finset.sum_comm
      _ = ∑ s ∈ I, edgeChanges G (fOpt s) :=
            Finset.sum_congr rfl (fun s _ => (edgeChanges_eq_sum_nonroot hG v₀ (fOpt s)).symm)
      _ = ∑ s ∈ I, parsimonyScore G leaf (mergeFn hH r s ∘ χ) :=
            Finset.sum_congr rfl (fun s _ => hfOpt_card s)
  exact hleft.trans (hmid.trans hright)

/-! ### Section 6: Quotient tree of convex fibers and pigeonhole contradiction -/

private def quotGraph {V : Type} (G : SimpleGraph V) (f : V → ℕ) (S : Finset ℕ) :
    SimpleGraph S where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u v : V, G.Adj u v ∧ f u = c₁.val ∧ f v = c₂.val
  symm := ⟨fun _ _ => fun ⟨hne, u, v, hadj, hu, hv⟩ => ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma quotGraph_isTree {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ)
    (hfext : IsExtension leaf χ f)
    (hfrange : ∀ v : V, f v ∈ Finset.univ.image χ)
    (hfconn : ∀ c ∈ Finset.univ.image χ, (G.induce {v : V | f v = c}).Connected) :
    (quotGraph G f (Finset.univ.image χ)).IsTree := by
  classical
  let S := Finset.univ.image χ
  let H := quotGraph G f S
  have hconn : H.Connected := by
    have hne : Nonempty S := by
      obtain ⟨v₀⟩ := hG.connected.nonempty
      exact ⟨⟨f v₀, hfrange v₀⟩⟩
    refine SimpleGraph.Connected.mk (fun c₁ c₂ => ?_)
    obtain ⟨⟨u, hu⟩⟩ := (hfconn c₁.val c₁.2).nonempty
    obtain ⟨⟨v, hv⟩⟩ := (hfconn c₂.val c₂.2).nonempty
    obtain ⟨p⟩ := hG.connected u v
    have lift : ∀ {a b : V}, G.Walk a b →
        H.Reachable ⟨f a, hfrange a⟩ ⟨f b, hfrange b⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ c₁ hadj _ ih =>
        by_cases hfab : f a₁ = f b₁
        · have heq : (⟨f a₁, hfrange a₁⟩ : S) = ⟨f b₁, hfrange b₁⟩ := Subtype.ext hfab
          rw [heq]
          exact ih
        · have hadjH : H.Adj ⟨f a₁, hfrange a₁⟩ ⟨f b₁, hfrange b₁⟩ :=
            ⟨fun heq => hfab (congrArg Subtype.val heq), a₁, b₁, hadj, rfl, rfl⟩
          exact hadjH.reachable.trans ih
    have hru : (⟨f u, hfrange u⟩ : S) = c₁ := Subtype.ext hu
    have hrv : (⟨f v, hfrange v⟩ : S) = c₂ := Subtype.ext hv
    simpa [hru, hrv] using lift p
  have hedge_le : H.edgeFinset.card ≤ edgeChanges G f := by
    let B := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => decide (f u ≠ f v), by
      intro u v; simp [ne_comm]⟩ e)
    let proj : Sym2 V → Sym2 S := Sym2.map (fun v => ⟨f v, hfrange v⟩)
    have hsurj : Set.SurjOn proj (B : Set (Sym2 V)) (H.edgeFinset : Set (Sym2 S)) := by
      intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      revert he
      refine Sym2.inductionOn e (fun c₁ c₂ hc => ?_)
      rcases hc with ⟨hne, u, v, hadj, hu, hv⟩
      refine ⟨s(u, v), ?_, ?_⟩
      · rw [Finset.mem_coe]
        simp only [B, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
        refine ⟨hadj, fun heq => hne (Subtype.ext (hu.symm.trans (heq.trans hv)))⟩
      · simp only [proj, Sym2.map_mk]
        have h1 : (⟨f u, hfrange u⟩ : S) = c₁ := Subtype.ext hu
        have h2 : (⟨f v, hfrange v⟩ : S) = c₂ := Subtype.ext hv
        rw [h1, h2]
    exact Finset.card_le_card_of_surjOn proj hsurj
  have hchanges : edgeChanges G f + 1 = Fintype.card S := by
    rw [Fintype.card_coe]
    exact (edgeChanges_and_parsimonyScore_of_convex_witness G hG leaf χ f hfext hfrange hfconn).1
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hge
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card]
  refine ⟨hconn, ?_⟩
  dsimp only [S, H] at hedge_le hchanges hge ⊢
  omega

private lemma isConvex_merge_adj {V : Type} {n : ℕ}
    (G : SimpleGraph V) (leaf : Fin n ↪ V) (χ : Fin n → ℕ) (f : V → ℕ)
    (hfext : IsExtension leaf χ f)
    (hfrange : ∀ v : V, f v ∈ Finset.univ.image χ)
    (hfconn : ∀ c ∈ Finset.univ.image χ, (G.induce {v : V | f v = c}).Connected)
    (c₁ c₂ : Finset.univ.image χ)
    (hadj : (quotGraph G f (Finset.univ.image χ)).Adj c₁ c₂) :
    let merge : ℕ → ℕ := fun x => if x = c₂.val then c₁.val else x
    IsConvex G leaf (merge ∘ χ) ∧ numStates (merge ∘ χ) + 1 = numStates χ := by
  intro merge
  let S := Finset.univ.image χ
  rcases hadj with ⟨hne, u₀, v₀, huv₀, hu₀, hv₀⟩
  have hne_val : c₁.val ≠ c₂.val := fun h => hne (Subtype.ext h)
  have himg : Finset.univ.image (merge ∘ χ) = S.erase c₂.val := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_erase, S]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : χ x = c₂.val
      · simp only [merge, if_pos hx]
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp c₁.2
        exact ⟨hne_val, y, hy⟩
      · simp only [merge, if_neg hx]
        exact ⟨hx, ⟨x, rfl⟩⟩
    · rintro ⟨hdne, ⟨x, rfl⟩⟩
      exact ⟨x, by simp [merge, if_neg hdne]⟩
  have hcard : numStates (merge ∘ χ) + 1 = numStates χ := by
    unfold numStates
    rw [himg, Finset.card_erase_add_one c₂.2]
  refine ⟨⟨merge ∘ f, fun x => congrArg merge (hfext x), ?_, ?_⟩, hcard⟩
  · intro v
    rw [himg]
    by_cases hfv : f v = c₂.val
    · simp only [Function.comp_apply, merge, if_pos hfv]
      exact Finset.mem_erase.mpr ⟨hne_val, c₁.2⟩
    · simp only [Function.comp_apply, merge, if_neg hfv]
      exact Finset.mem_erase.mpr ⟨hfv, hfrange v⟩
  · intro d hd
    rw [himg] at hd
    rcases Finset.mem_erase.mp hd with ⟨hdne, hdS⟩
    by_cases hdc₁ : d = c₁.val
    · subst hdc₁
      have hfib_eq : {v : V | (merge ∘ f) v = c₁.val} = {v : V | f v = c₁.val} ∪ {v : V | f v = c₂.val} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Function.comp_apply, merge]
        by_cases hfv : f v = c₂.val
        · simp [hfv]
        · simp [hfv]
      have hu₀_mem : (merge ∘ f) u₀ = c₁.val := by
        simp [merge, hu₀, hne_val]
      have hv₀_mem : (merge ∘ f) v₀ = c₁.val := by
        simp [merge, hv₀]
      have hreach_u₀ : ∀ w : {v : V | (merge ∘ f) v = c₁.val},
          (G.induce {v : V | (merge ∘ f) v = c₁.val}).Reachable w ⟨u₀, hu₀_mem⟩ := by
        intro ⟨w, hw⟩
        have hmem_union : f w = c₁.val ∨ f w = c₂.val := by
          have : w ∈ {v : V | f v = c₁.val} ∪ {v : V | f v = c₂.val} := hfib_eq ▸ hw
          exact this
        rcases hmem_union with hw1 | hw2
        · obtain ⟨p⟩ := (hfconn c₁.val c₁.2) ⟨w, hw1⟩ ⟨u₀, hu₀⟩
          have lift : ∀ {a b : {v : V | f v = c₁.val}},
              (G.induce {v : V | f v = c₁.val}).Walk a b →
              (G.induce {v : V | (merge ∘ f) v = c₁.val}).Reachable
                ⟨a.1, hfib_eq.symm ▸ Or.inl a.2⟩ ⟨b.1, hfib_eq.symm ▸ Or.inl b.2⟩ := by
            intro a b q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hadj _ ih =>
              have hstep : (G.induce {v : V | (merge ∘ f) v = c₁.val}).Adj
                  ⟨x.1, hfib_eq.symm ▸ Or.inl x.2⟩ ⟨y.1, hfib_eq.symm ▸ Or.inl y.2⟩ := hadj
              exact hstep.reachable.trans ih
          exact lift p
        · obtain ⟨p⟩ := (hfconn c₂.val c₂.2) ⟨w, hw2⟩ ⟨v₀, hv₀⟩
          have lift : ∀ {a b : {v : V | f v = c₂.val}},
              (G.induce {v : V | f v = c₂.val}).Walk a b →
              (G.induce {v : V | (merge ∘ f) v = c₁.val}).Reachable
                ⟨a.1, hfib_eq.symm ▸ Or.inr a.2⟩ ⟨b.1, hfib_eq.symm ▸ Or.inr b.2⟩ := by
            intro a b q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hadj _ ih =>
              have hstep : (G.induce {v : V | (merge ∘ f) v = c₁.val}).Adj
                  ⟨x.1, hfib_eq.symm ▸ Or.inr x.2⟩ ⟨y.1, hfib_eq.symm ▸ Or.inr y.2⟩ := hadj
              exact hstep.reachable.trans ih
          have hstep0 : (G.induce {v : V | (merge ∘ f) v = c₁.val}).Adj
              ⟨v₀, hv₀_mem⟩ ⟨u₀, hu₀_mem⟩ := huv₀.symm
          exact (lift p).trans hstep0.reachable
      have : Nonempty {v : V | (merge ∘ f) v = c₁.val} := ⟨⟨u₀, hu₀_mem⟩⟩
      exact SimpleGraph.Connected.mk (fun a b => (hreach_u₀ a).trans (hreach_u₀ b).symm)
    · have hfib : {v : V | (merge ∘ f) v = d} = {v : V | f v = d} := by
        ext v
        simp only [Set.mem_ofPred_eq, Function.comp_apply, merge]
        by_cases hfv : f v = c₂.val
        · simp [hfv, Ne.symm hdc₁, Ne.symm hdne]
        · simp [hfv]
      rw [hfib]
      exact hfconn d hdS

private lemma exists_smaller_optimal_convex {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n : ℕ}
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (hG₁ : G₁.IsTree) (leaf₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (hG₂ : G₂.IsTree) (leaf₂ : Fin n ↪ V₂)
    (χ : Fin n → ℕ)
    (hk : 1 ≤ dMP G₁ leaf₁ G₂ leaf₂)
    (hm_gt : dMP G₁ leaf₁ G₂ leaf₂ + 2 ≤ numStates χ)
    (hopt : Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) =
      dMP G₁ leaf₁ G₂ leaf₂)
    (hle : parsimonyScore G₁ leaf₁ χ ≤ parsimonyScore G₂ leaf₂ χ)
    (hconv : IsConvex G₁ leaf₁ χ) :
    ∃ χ' : Fin n → ℕ,
      Nat.dist (parsimonyScore G₁ leaf₁ χ') (parsimonyScore G₂ leaf₂ χ') =
        dMP G₁ leaf₁ G₂ leaf₂ ∧
      IsConvex G₁ leaf₁ χ' ∧
      parsimonyScore G₁ leaf₁ χ' ≤ parsimonyScore G₂ leaf₂ χ' ∧
      numStates χ' < numStates χ := by
  classical
  let k := dMP G₁ leaf₁ G₂ leaf₂
  let m := numStates χ
  have hm3 : 3 ≤ m := by omega
  obtain ⟨f, hfext, hfrange, hfconn⟩ := hconv
  let H := quotGraph G₁ f (Finset.univ.image χ)
  have hH : H.IsTree := quotGraph_isTree G₁ hG₁ leaf₁ χ f hfext hfrange hfconn
  let r : Finset.univ.image χ := hH.connected.nonempty.some
  have hs1 : parsimonyScore G₁ leaf₁ χ + 1 = m :=
    (edgeChanges_and_parsimonyScore_of_convex_witness G₁ hG₁ leaf₁ χ f hfext hfrange hfconn).2
  let C := parsimonyScore G₂ leaf₂ χ
  have hC : C = m - 1 + k := by
    unfold Nat.dist at hopt
    omega
  have hmerge := spanning_tree_merger_ineq G₂ hG₂ leaf₂ χ hm3 H hH r
  let I : Finset (Finset.univ.image χ) := Finset.univ.filter (fun s => s ≠ r)
  have hI_card : I.card = m - 1 := by
    have hIeq : I = Finset.univ.erase r := by
      ext s
      simp [I]
    rw [hIeq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_coe]
    rfl
  have hex : ∃ s ∈ I, C ≤ parsimonyScore G₂ leaf₂ (mergeFn hH r s ∘ χ) + 1 := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ s ∈ I, parsimonyScore G₂ leaf₂ (mergeFn hH r s ∘ χ) ≤ (m - 1) * (C - 2) := by
      calc
        ∑ s ∈ I, parsimonyScore G₂ leaf₂ (mergeFn hH r s ∘ χ)
            ≤ ∑ _s ∈ I, (C - 2) :=
              Finset.sum_le_sum (fun s hs => by have := hall s hs; omega)
        _ = (m - 1) * (C - 2) := by rw [Finset.sum_const, hI_card, smul_eq_mul]
    have hcomb : (m - 2) * C ≤ (m - 1) * (C - 2) := hmerge.trans hsum_le
    have hCge2 : 2 ≤ C := by omega
    have hCm : (C : ℤ) = (m : ℤ) - 1 + (k : ℤ) := by omega
    have hkm : (k : ℤ) + 2 ≤ (m : ℤ) := by omega
    zify [show 2 ≤ m by omega, show 1 ≤ m by omega, hCge2] at hcomb
    nlinarith
  obtain ⟨s, hsI, hCs⟩ := hex
  have hsne : s ≠ r := (Finset.mem_filter.mp hsI).2
  have hadjH : H.Adj (treeParent hH r s) s := (treeParent_adj hH r s hsne).symm
  obtain ⟨hconv', hm'⟩ := isConvex_merge_adj G₁ leaf₁ χ f hfext hfrange hfconn
    (treeParent hH r s) s hadjH
  let χ' := mergeFn hH r s ∘ χ
  have hm'_eq : numStates χ' + 1 = m := hm'
  have hs1' : parsimonyScore G₁ leaf₁ χ' + 1 = numStates χ' :=
    parsimonyScore_add_one_eq_numStates_of_isConvex G₁ hG₁ leaf₁ χ' hconv'
  have hdist_le := dist_le_dMP G₁ leaf₁ G₂ leaf₂ χ'
  have hCs' : C ≤ parsimonyScore G₂ leaf₂ χ' + 1 := hCs
  refine ⟨χ', ?_, hconv', ?_, ?_⟩
  · unfold Nat.dist at hdist_le ⊢
    dsimp only [k, m, C] at hC hm_gt hk hm'_eq hs1' hdist_le hCs' ⊢
    omega
  · dsimp only [k, m, C] at hC hm_gt hk hm'_eq hs1' hdist_le hCs' ⊢
    omega
  · dsimp only [m] at hm'_eq ⊢
    omega

theorem proof :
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
  classical
  intro n hn V₁ _ _ G₁ _ leaf₁ hT₁ V₂ _ _ G₂ _ leaf₂ hT₂
  have hG₁ : G₁.IsTree := hT₁.1
  have hG₂ : G₂.IsTree := hT₂.1
  let k := dMP G₁ leaf₁ G₂ leaf₂
  by_cases hk0 : k = 0
  · refine ⟨fun _ => 0, ?_, Or.inl (isConvex_const hn G₁ hG₁.connected leaf₁ 0), ?_⟩
    · rw [parsimonyScore_const, parsimonyScore_const, Nat.dist_self]
      exact hk0.symm
    · rw [numStates_const hn 0]
      omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let Good : (Fin n → ℕ) → Prop := fun χ =>
      Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) = k ∧
      ((IsConvex G₁ leaf₁ χ ∧ parsimonyScore G₁ leaf₁ χ ≤ parsimonyScore G₂ leaf₂ χ) ∨
       (IsConvex G₂ leaf₂ χ ∧ parsimonyScore G₂ leaf₂ χ ≤ parsimonyScore G₁ leaf₁ χ))
    have hex_good : ∃ m : ℕ, ∃ χ : Fin n → ℕ, Good χ ∧ numStates χ = m := by
      obtain ⟨χ₀, hχ₀⟩ := exists_optimal_character G₁ leaf₁ G₂ leaf₂
      by_cases hle : parsimonyScore G₁ leaf₁ χ₀ ≤ parsimonyScore G₂ leaf₂ χ₀
      · obtain ⟨χ, hopt, hconv, hle'⟩ :=
          exists_optimal_convex_of_le hn G₁ hG₁ leaf₁ G₂ leaf₂ χ₀ hle hχ₀
        exact ⟨numStates χ, χ, ⟨hopt, Or.inl ⟨hconv, hle'⟩⟩, rfl⟩
      · have hle2 : parsimonyScore G₂ leaf₂ χ₀ ≤ parsimonyScore G₁ leaf₁ χ₀ :=
          Nat.le_of_not_ge hle
        have hχ₀' : Nat.dist (parsimonyScore G₂ leaf₂ χ₀) (parsimonyScore G₁ leaf₁ χ₀) =
            dMP G₂ leaf₂ G₁ leaf₁ := by
          rw [Nat.dist_comm, ← dMP_comm]
          exact hχ₀
        obtain ⟨χ, hopt, hconv, hle'⟩ :=
          exists_optimal_convex_of_le hn G₂ hG₂ leaf₂ G₁ leaf₁ χ₀ hle2 hχ₀'
        have hopt' : Nat.dist (parsimonyScore G₁ leaf₁ χ) (parsimonyScore G₂ leaf₂ χ) = k := by
          rw [Nat.dist_comm]
          simpa [k, dMP_comm] using hopt
        exact ⟨numStates χ, χ, ⟨hopt', Or.inr ⟨hconv, hle'⟩⟩, rfl⟩
    let m := Nat.find hex_good
    obtain ⟨χ, hχgood, hχcard⟩ := Nat.find_spec hex_good
    have hm_le : m ≤ k + 1 := by
      by_contra hgt
      have hm_gt : k + 2 ≤ numStates χ := by omega
      rcases hχgood.2 with ⟨hconv, hle⟩ | ⟨hconv, hle⟩
      · obtain ⟨χ', hopt', hconv', hle', hlt'⟩ :=
          exists_smaller_optimal_convex G₁ hG₁ leaf₁ G₂ hG₂ leaf₂ χ hk1 hm_gt hχgood.1 hle hconv
        exact Nat.find_min hex_good (hχcard ▸ hlt') ⟨χ', ⟨hopt', Or.inl ⟨hconv', hle'⟩⟩, rfl⟩
      · have hk1' : 1 ≤ dMP G₂ leaf₂ G₁ leaf₁ := by rwa [← dMP_comm]
        have hm_gt' : dMP G₂ leaf₂ G₁ leaf₁ + 2 ≤ numStates χ := by rwa [← dMP_comm]
        have hopt2 : Nat.dist (parsimonyScore G₂ leaf₂ χ) (parsimonyScore G₁ leaf₁ χ) =
            dMP G₂ leaf₂ G₁ leaf₁ := by
          rw [Nat.dist_comm, ← dMP_comm]
          exact hχgood.1
        obtain ⟨χ', hopt', hconv', hle', hlt'⟩ :=
          exists_smaller_optimal_convex G₂ hG₂ leaf₂ G₁ hG₁ leaf₁ χ hk1' hm_gt' hopt2 hle hconv
        have hopt'' : Nat.dist (parsimonyScore G₁ leaf₁ χ') (parsimonyScore G₂ leaf₂ χ') = k := by
          rw [Nat.dist_comm]
          simpa [k, dMP_comm] using hopt'
        exact Nat.find_min hex_good (hχcard ▸ hlt') ⟨χ', ⟨hopt'', Or.inr ⟨hconv', hle'⟩⟩, rfl⟩
    refine ⟨χ, hχgood.1, ?_, by omega⟩
    rcases hχgood.2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2

end Bio.mp_distance_number_of_states
