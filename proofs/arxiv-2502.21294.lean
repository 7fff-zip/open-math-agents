import OMAStatements.S_arxiv_2502_21294

/-!
A matrix proof of Theorem 10 of Beers and Botnan,
https://arxiv.org/abs/2502.21294.
Vertex deletion and links give a block triangular rank estimate. For a cone, the
matched faces give diagonal submatrices of full rank. These estimates use only
the nonzero pattern of the boundary matrices.
-/

namespace Proof_S_arxiv_2502_21294

open Finset Matrix
open scoped BigOperators

universe u
variable {K : Type u} [Field K]

/-- The two diagonal blocks of a block triangular matrix give a lower bound on its rank. -/
private lemma rank_blocks {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    (M : Matrix (a ⊕ b) (c ⊕ d) K)
    (hz : ∀ i j, M (Sum.inr i) (Sum.inl j) = 0) :
    (M.submatrix Sum.inl Sum.inl).rank + (M.submatrix Sum.inr Sum.inr).rank ≤ M.rank := by
  classical
  let S := Submodule.span K (Set.range M.col)
  let p : S →ₗ[K] (b → K) := (LinearMap.funLeft K K Sum.inr).comp S.subtype
  let q : LinearMap.ker p →ₗ[K] (a → K) :=
    (LinearMap.funLeft K K Sum.inl).comp (S.subtype.comp (LinearMap.ker p).subtype)
  have hcol (j : c ⊕ d) : M.col j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hr : Submodule.span K (Set.range (M.submatrix Sum.inr Sum.inr).col) ≤
      LinearMap.range p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨M.col (Sum.inr j), hcol _⟩, rfl⟩
  have hl : Submodule.span K (Set.range (M.submatrix Sum.inl Sum.inl).col) ≤
      LinearMap.range q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hker : (⟨M.col (Sum.inl j), hcol _⟩ : S) ∈ LinearMap.ker p := by
      apply LinearMap.mem_ker.mpr
      funext i
      exact hz i j
    exact ⟨⟨⟨M.col (Sum.inl j), hcol _⟩, hker⟩, rfl⟩
  simp only [Matrix.rank_eq_finrank_span_cols]
  have hp := Submodule.finrank_mono hr
  have hq := (Submodule.finrank_mono hl).trans q.finrank_range_le
  have he := p.finrank_range_add_finrank_ker
  change _ + _ ≤ Module.finrank K S
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} {V W : Finset (Fin n)}

private abbrev Face (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (t : ℕ) :=
  {s : Finset (Fin n) // s.card = t ∧ G.IsClique (s : Set (Fin n)) ∧ s ⊆ V}

noncomputable local instance (t : ℕ) : Fintype (Face G V t) := Fintype.ofFinite _

private abbrev Matrices (K : Type u) (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) :=
  (t : ℕ) → Matrix (Face G V t) (Face G V (t + 1)) K

private def Incidence (D : Matrices K G V) : Prop :=
  ∀ t a b, D t a b ≠ 0 ↔ a.val ⊆ b.val

private noncomputable def neighbors (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact V.filter (G.Adj v)

@[local simp] private lemma mem_neighbors {v x : Fin n} :
    x ∈ neighbors G V v ↔ x ∈ V ∧ G.Adj v x := by
  classical
  simp [neighbors]

private def includeFace (h : W ⊆ V) {t : ℕ} (a : Face G W t) : Face G V t :=
  ⟨a.val, a.prop.1, a.prop.2.1, a.prop.2.2.trans h⟩

private def restrict (D : Matrices K G V) (h : W ⊆ V) : Matrices K G W :=
  fun t => (D t).submatrix (includeFace h) (includeFace h)

private lemma restrict_incidence {D : Matrices K G V} (hD : Incidence D) (h : W ⊆ V) :
    Incidence (restrict D h) := by
  intro t a b
  exact hD t (includeFace h a) (includeFace h b)

private def insertFace {v : Fin n} (hv : v ∈ V) {t : ℕ}
    (a : Face G (neighbors G V v) t) : Face G V (t + 1) := by
  classical
  have ha : ∀ x ∈ a.val, x ∈ V ∧ G.Adj v x := fun x hx =>
    mem_neighbors.mp (a.prop.2.2 hx)
  have hnot : v ∉ a.val := fun h => G.irrefl (ha v h).2
  refine ⟨insert v a.val, by rw [card_insert_of_notMem hnot, a.prop.1], ?_, ?_⟩
  · rw [coe_insert, G.isClique_insert]
    exact ⟨a.prop.2.1, fun x hx _ => (ha x hx).2⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hv
    · exact (ha x hx).1

private def linkMatrices (D : Matrices K G V) {v : Fin n} (hv : v ∈ V) :
    Matrices K G (neighbors G V v) :=
  fun t => (D (t + 1)).submatrix (insertFace hv) (insertFace hv)

private lemma insertFace_val {v : Fin n} (hv : v ∈ V) {t : ℕ}
    (a : Face G (neighbors G V v) t) :
    (insertFace hv a).val = insert v a.val := by
  classical
  rfl

private lemma not_mem_link {v : Fin n} {t : ℕ} (a : Face G (neighbors G V v) t) :
    v ∉ a.val := fun h => G.irrefl (mem_neighbors.mp (a.prop.2.2 h)).2

private lemma link_incidence {D : Matrices K G V} (hD : Incidence D)
    {v : Fin n} (hv : v ∈ V) : Incidence (linkMatrices D hv) := by
  classical
  intro t a b
  change D (t + 1) (insertFace hv a) (insertFace hv b) ≠ 0 ↔ _
  rw [hD, insertFace_val, insertFace_val]
  constructor
  · intro h x hx
    rcases mem_insert.mp (h (mem_insert_of_mem hx)) with rfl | hx'
    · exact (not_mem_link a hx).elim
    · exact hx'
  · intro h x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (h hx)

private def eraseFace {v : Fin n} {t : ℕ} (a : Face G V (t + 1))
    (ha : v ∈ a.val) : Face G (neighbors G V v) t := by
  classical
  refine ⟨a.val.erase v, by rw [card_erase_of_mem ha, a.prop.1, Nat.add_sub_cancel],
    ?_, ?_⟩
  · intro x hx y hy hxy
    exact a.prop.2.1 (erase_subset v a.val hx) (erase_subset v a.val hy) hxy
  · intro x hx
    have he := mem_erase.mp hx
    exact mem_neighbors.mpr ⟨a.prop.2.2 he.2, a.prop.2.1 ha he.2 (Ne.symm he.1)⟩

private lemma eraseFace_val {v : Fin n} {t : ℕ} (a : Face G V (t + 1))
    (ha : v ∈ a.val) : (eraseFace a ha).val = a.val.erase v := by
  classical
  rfl

private lemma include_erase_val {v : Fin n} {t : ℕ} (a : Face G (V.erase v) t) :
    v ∉ a.val := fun h => notMem_erase v V (a.prop.2.2 h)

private noncomputable def partitionFace {v : Fin n} {t : ℕ} (a : Face G V (t + 1)) :
    Face G (V.erase v) (t + 1) ⊕ Face G (neighbors G V v) t := by
  classical
  exact if h : v ∈ a.val then Sum.inr (eraseFace a h)
    else Sum.inl ⟨a.val, a.prop.1, a.prop.2.1, fun x hx =>
      mem_erase.mpr ⟨fun he => h (he ▸ hx), a.prop.2.2 hx⟩⟩

private noncomputable def splitFaces {v : Fin n} (hv : v ∈ V) (t : ℕ) :
    Face G (V.erase v) (t + 1) ⊕ Face G (neighbors G V v) t ≃ Face G V (t + 1) := by
  classical
  refine
    { toFun := Sum.elim (includeFace (erase_subset v V)) (insertFace hv)
      invFun := partitionFace
      left_inv := ?_
      right_inv := ?_ }
  · rintro (a | a)
    · change partitionFace (includeFace (erase_subset v V) a) = Sum.inl a
      have h : v ∉ (includeFace (erase_subset v V) a).val := include_erase_val a
      unfold partitionFace
      rw [dif_neg h]
      rfl
    · change partitionFace (insertFace hv a) = Sum.inr a
      have h : v ∈ (insertFace hv a).val := by simp [insertFace_val]
      unfold partitionFace
      rw [dif_pos h, Sum.inr.injEq]
      apply Subtype.ext
      rw [eraseFace_val, insertFace_val, erase_insert (not_mem_link a)]
  · intro a
    unfold partitionFace
    by_cases h : v ∈ a.val
    · simp only [dif_pos h, Sum.elim_inr]
      apply Subtype.ext
      rw [insertFace_val, eraseFace_val, insert_erase h]
    · simp only [dif_neg h, Sum.elim_inl]
      rfl

private lemma split_card {v : Fin n} (hv : v ∈ V) (t : ℕ) :
    Nat.card (Face G V (t + 1)) =
      Nat.card (Face G (V.erase v) (t + 1)) + Nat.card (Face G (neighbors G V v) t) := by
  rw [← Nat.card_congr (splitFaces hv t), Nat.card_sum]

private lemma rank_restrict (D : Matrices K G V) (h : W ⊆ V) (t : ℕ) :
    (restrict D h t).rank ≤ (D t).rank :=
  Matrix.rank_submatrix_le _ _ _

private lemma split_rank {D : Matrices K G V} (hD : Incidence D)
    {v : Fin n} (hv : v ∈ V) (t : ℕ) :
    (restrict D (erase_subset v V) (t + 1)).rank + (linkMatrices D hv t).rank ≤
      (D (t + 1)).rank := by
  classical
  let M := (D (t + 1)).submatrix (splitFaces hv t) (splitFaces hv (t + 1))
  have h := rank_blocks M (by
    intro i j
    apply not_ne_iff.mp
    intro h
    have hs : (insertFace hv i).val ⊆ j.val := (hD _ _ _).mp h
    exact include_erase_val j (hs (by simp [insertFace_val])))
  exact h.trans (Matrix.rank_submatrix_le _ _ _)

private noncomputable def downRank (D : Matrices K G V) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (D t).rank

private noncomputable def residual (D : Matrices K G V) (t : ℕ) : ℕ :=
  Nat.card (Face G V t) - downRank D t - (D t).rank

private lemma residual_split {D : Matrices K G V} (hD : Incidence D)
    {v : Fin n} (hv : v ∈ V) (t : ℕ) :
    residual D (t + 1) ≤ residual (restrict D (erase_subset v V)) (t + 1) +
      residual (linkMatrices D hv) t := by
  have hc := split_card (G := G) hv t
  have hu := split_rank hD hv t
  have hd : downRank (restrict D (erase_subset v V)) (t + 1) +
      downRank (linkMatrices D hv) t ≤ downRank D (t + 1) := by
    cases t with
    | zero => simpa only [downRank, add_zero] using rank_restrict D (erase_subset v V) 0
    | succ t => exact split_rank hD hv t
  unfold residual
  omega

private lemma residual_zero_degree (D : Matrices K G V) : residual D 0 ≤ 1 := by
  have : Subsingleton (Face G V 0) := ⟨fun a b => Subtype.ext
    ((card_eq_zero.mp a.prop.1).trans (card_eq_zero.mp b.prop.1).symm)⟩
  have h : Nat.card (Face G V 0) ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  unfold residual
  omega

private lemma residual_empty (D : Matrices K G (∅ : Finset (Fin n))) (t : ℕ) :
    residual D (t + 1) = 0 := by
  have : IsEmpty (Face G (∅ : Finset (Fin n)) (t + 1)) := ⟨fun a => by
    have h := card_le_card a.prop.2.2
    rw [a.prop.1, card_empty] at h
    omega⟩
  simp [residual, Nat.card_eq_fintype_card]

private lemma cone_rank {D : Matrices K G V} (hD : Incidence D)
    {v : Fin n} (hv : v ∈ V) (hall : ∀ x ∈ V.erase v, G.Adj v x) (t : ℕ) :
    Nat.card (Face G (V.erase v) t) ≤ (D t).rank := by
  classical
  have hs : V.erase v ⊆ neighbors G V v :=
    fun x hx => mem_neighbors.mpr ⟨erase_subset v V hx, hall x hx⟩
  let i : Face G (V.erase v) t → Face G V t := includeFace (erase_subset v V)
  let j : Face G (V.erase v) t → Face G V (t + 1) :=
    fun a => insertFace hv (includeFace hs a)
  let M := (D t).submatrix i j
  have hm : M = Matrix.diagonal (fun a => M a a) := by
    ext a b
    by_cases he : a = b
    · subst b
      simp
    · rw [Matrix.diagonal_apply_ne _ he]
      apply not_ne_iff.mp
      intro hn
      have hab := (hD t (i a) (j b)).mp hn
      change a.val ⊆ (j b).val at hab
      have hab' : a.val ⊆ b.val := by
        intro x hx
        have h := hab hx
        change x ∈ (insertFace hv (includeFace hs b)).val at h
        rw [insertFace_val, mem_insert] at h
        exact h.resolve_left (fun he => include_erase_val a (he ▸ hx))
      exact he (Subtype.ext (eq_of_subset_of_card_le hab' (by rw [a.prop.1, b.prop.1])))
  have hn (a : Face G (V.erase v) t) : M a a ≠ 0 := by
    apply (hD t (i a) (j a)).mpr
    change a.val ⊆ (insertFace hv (includeFace hs a)).val
    rw [insertFace_val]
    exact subset_insert _ _
  have hr : M.rank = Nat.card (Face G (V.erase v) t) := by
    conv_lhs => rw [hm, Matrix.rank_diagonal]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := Subtype.val, invFun := fun a => ⟨a, hn a⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← hr]
  exact Matrix.rank_submatrix_le _ _ _

private lemma cone_residual {D : Matrices K G V} (hD : Incidence D)
    {v : Fin n} (hv : v ∈ V) (hall : ∀ x ∈ V.erase v, G.Adj v x) (t : ℕ) :
    residual D (t + 1) = 0 := by
  have hs : neighbors G V v = V.erase v := by
    classical
    ext x
    rw [mem_neighbors, mem_erase]
    exact ⟨fun h => ⟨fun he => G.irrefl (he ▸ h.2), h.1⟩,
      fun h => ⟨h.2, hall x (mem_erase.mpr h)⟩⟩
  have hc := split_card (G := G) hv t
  rw [hs] at hc
  have hl := cone_rank hD hv hall t
  have hu := cone_rank hD hv hall (t + 1)
  unfold residual
  rw [downRank]
  omega

/-- The largest product of (t) nonnegative integers whose sum, plus (t), is at most (n). -/
private def weights (n t : ℕ) : Finset (Fin t → Fin (n + 1)) :=
  univ.filter (fun f => (∑ i, (f i).val) + t ≤ n)

private def best (n t : ℕ) : ℕ :=
  (weights n t).sup (fun f => ∏ i, (f i).val)

private lemma le_best {n t : ℕ} (f : Fin t → ℕ) (hf : (∑ i, f i) + t ≤ n) :
    (∏ i, f i) ≤ best n t := by
  let g (i : Fin t) : Fin (n + 1) := ⟨f i, by
    have h : f i ≤ ∑ j, f j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega⟩
  have hg : g ∈ weights n t := mem_filter.mpr ⟨mem_univ _, hf⟩
  exact Finset.le_sup (f := fun f : Fin t → Fin (n + 1) => ∏ i, (f i).val) hg

private lemma best_mono {n m t : ℕ} (hn : n ≤ m) : best n t ≤ best m t := by
  apply Finset.sup_le
  intro f hf
  exact le_best (fun i => (f i).val) ((mem_filter.mp hf).2.trans hn)

private lemma one_le_best (n : ℕ) : 1 ≤ best n 0 := by
  simpa using le_best (n := n) (fun _ : Fin 0 => 0) (by simp)

private lemma best_step {d m n : ℕ} (h : d + 1 + m ≤ n) (t : ℕ) :
    d * best m t ≤ best n (t + 1) := by
  classical
  by_cases hne : (weights m t).Nonempty
  · obtain ⟨f, hf, he⟩ := (weights m t).exists_mem_eq_sup hne
      (fun f => ∏ i, (f i).val)
    have hb := (mem_filter.mp hf).2
    let g : Fin (t + 1) → ℕ := Fin.cons d (fun i => (f i).val)
    have hg : (∑ i, g i) + (t + 1) ≤ n := by
      rw [Fin.sum_univ_succ]
      change d + (∑ i, (f i).val) + (t + 1) ≤ n
      omega
    have hp := le_best g hg
    rw [Fin.prod_univ_succ] at hp
    unfold best at ⊢
    rw [he]
    exact hp
  · simp [best, not_nonempty_iff_eq_empty.mp hne]

private lemma with_pair_sum {t : ℕ} (f : Fin t → ℕ) {i j : Fin t} (h : i ≠ j) :
    (∑ x, f x) = f i + f j + ∑ x ∈ (univ.erase i).erase j, f x := by
  rw [sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have hj : j ∈ (univ : Finset (Fin t)).erase i := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  rw [sum_eq_add_sum_sdiff_singleton_of_mem hj, sdiff_singleton_eq_erase, add_assoc]

private lemma with_pair_prod {t : ℕ} (f : Fin t → ℕ) {i j : Fin t} (h : i ≠ j) :
    (∏ x, f x) = f i * f j * ∏ x ∈ (univ.erase i).erase j, f x := by
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have hj : j ∈ (univ : Finset (Fin t)).erase i := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hj, sdiff_singleton_eq_erase, mul_assoc]

/-- Transferring one unit from a larger factor to a smaller one does not decrease their product. -/
private lemma balance {t : ℕ} (f : Fin t → ℕ) :
    ∃ g : Fin t → ℕ, (∑ i, g i) = (∑ i, f i) ∧ (∏ i, f i) ≤ (∏ i, g i) ∧
      ∀ i j, g j ≤ g i + 1 := by
  generalize hm : (∑ i, f i ^ 2) = m
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases h : ∀ i j, f j ≤ f i + 1
    · exact ⟨f, rfl, le_rfl, h⟩
    · push Not at h
      obtain ⟨i, j, hij⟩ := h
      have hn : i ≠ j := by
        intro h
        subst j
        omega
      let g := Function.update (Function.update f i (f i + 1)) j (f j - 1)
      have hi : g i = f i + 1 := by simp [g, hn]
      have hj : g j = f j - 1 := by simp [g]
      have hsame (x : Fin t) (hx : x ∈ (univ.erase i).erase j) : g x = f x := by
        have h₁ := (mem_erase.mp hx)
        have h₂ := (mem_erase.mp h₁.2)
        simp [g, h₁.1, h₂.1]
      have hsum : (∑ x, g x) = ∑ x, f x := by
        rw [with_pair_sum g hn, with_pair_sum f hn, hi, hj]
        exact congrArg₂ (· + ·) (by omega) (sum_congr rfl hsame)
      have hprod : (∏ x, f x) ≤ ∏ x, g x := by
        rw [with_pair_prod g hn, with_pair_prod f hn, hi, hj, prod_congr rfl hsame]
        apply Nat.mul_le_mul_right
        have hfj : f j - 1 + 1 = f j := by omega
        nlinarith [Nat.sub_add_cancel (show 1 ≤ f j by omega)]
      have hsq : (∑ x, g x ^ 2) < ∑ x, f x ^ 2 := by
        rw [with_pair_sum (fun x => g x ^ 2) hn, with_pair_sum (fun x => f x ^ 2) hn]
        simp only [hi, hj]
        rw [sum_congr rfl (fun x hx => congrArg (fun z : ℕ => z ^ 2) (hsame x hx))]
        have hfj : f j - 1 + 1 = f j := by omega
        nlinarith [Nat.sub_add_cancel (show 1 ≤ f j by omega)]
      rw [hm] at hsq
      obtain ⟨b, hbs, hbp, hbb⟩ := ih _ hsq g rfl
      exact ⟨b, hbs.trans hsum, hprod.trans hbp, hbb⟩

private lemma product_formula (n k : ℕ) (f : Fin (k + 1) → ℕ)
    (hf : (∑ i, f i) + (k + 1) = n) (hb : ∀ i j, f j ≤ f i + 1) :
    (∏ i, f i) =
      ((n + k) / (k + 1) - 1) ^ (n % (k + 1)) *
        (n / (k + 1) - 1) ^ ((k + 1) - n % (k + 1)) := by
  obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset (Fin (k + 1))) f
    ⟨0, mem_univ _⟩
  let p := f a
  let s := (univ : Finset (Fin (k + 1))).filter (fun i => f i ≠ p)
  let s' := (univ : Finset (Fin (k + 1))).filter (fun i => ¬ f i ≠ p)
  let r := s.card
  have hre : r + s'.card = k + 1 := by
    simpa [s, s', r] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + 1)))) (fun i => f i ≠ p)
  have hr : r < k + 1 := by
    have h : s ⊂ (univ : Finset (Fin (k + 1))) :=
      filter_ssubset.mpr ⟨a, mem_univ _, fun h => h rfl⟩
    simpa [r] using card_lt_card h
  have hs (i : Fin (k + 1)) (hi : i ∈ s) : f i = p + 1 := by
    have hmin : p ≤ f i := ha i (mem_univ _)
    have hmax : f i ≤ p + 1 := hb a i
    have he := (mem_filter.mp hi).2
    omega
  have hs' (i : Fin (k + 1)) (hi : i ∈ s') : f i = p :=
    not_not.mp (mem_filter.mp hi).2
  have hsum : (∑ i, f i) = (k + 1) * p + r := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => f i ≠ p) f]
    change (∑ i ∈ s, f i) + (∑ i ∈ s', f i) = _
    rw [sum_const_nat hs, sum_const_nat hs']
    change r * (p + 1) + s'.card * p = _
    rw [Nat.mul_add, mul_one, add_right_comm, ← Nat.add_mul, hre]
  have hprod : (∏ i, f i) = (p + 1)^r * p^(k + 1 - r) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => f i ≠ p) f]
    change (∏ i ∈ s, f i) * (∏ i ∈ s', f i) = _
    rw [prod_congr rfl hs, prod_congr rfl hs', prod_const, prod_const]
    have he : s'.card = k + 1 - r := by omega
    rw [he]
  have hn : n = (k + 1) * (p + 1) + r := by
    rw [hsum] at hf
    rw [Nat.mul_add, mul_one]
    omega
  have hq : n / (k + 1) = p + 1 := by
    rw [hn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have hmod : n % (k + 1) = r := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hprod, hq, hmod, Nat.add_sub_cancel]
  by_cases hz : r = 0
  · simp [hz]
  · have he : n + k = (k + 1) * (p + 2) + (r - 1) := by
      simp only [hn, Nat.mul_add, Nat.mul_one]
      omega
    have hceil : (n + k) / (k + 1) = p + 2 := by
      rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show r - 1 < k + 1 by omega),
        add_zero]
    rw [hceil]
    rfl

private lemma best_formula (n k : ℕ) :
    best n (k + 1) ≤
      ((n + k) / (k + 1) - 1) ^ (n % (k + 1)) *
        (n / (k + 1) - 1) ^ ((k + 1) - n % (k + 1)) := by
  apply Finset.sup_le
  intro a ha
  let f (i : Fin (k + 1)) := (a i).val
  have hs : (∑ i, f i) + (k + 1) ≤ n := (mem_filter.mp ha).2
  let x := n - ((∑ i, f i) + (k + 1))
  let g := Function.update f 0 (f 0 + x)
  have hgs : (∑ i, g i) + (k + 1) = n := by
    dsimp only [g]
    rw [sum_update_of_mem (mem_univ 0)]
    have h := sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ 0) f
    dsimp [x]
    omega
  have hprod : (∏ i, f i) ≤ ∏ i, g i := by
    apply Finset.prod_le_prod'
    intro i _
    by_cases h : i = 0
    · subst i
      simp [g]
    · simp [g, h]
  obtain ⟨b, hbs, hbp, hbb⟩ := balance g
  rw [← hbs] at hgs
  exact hprod.trans (hbp.trans_eq (product_formula n k b hgs hbb))


/-- Successive deletions leave a cone and contribute at most one link term per deletion. -/
private lemma erase_bound (t C : ℕ) (v : Fin n) (T : Finset (Fin n)) :
    ∀ (V : Finset (Fin n)) (D : Matrices K G V), Incidence D →
      v ∈ V → T ⊆ V.erase v →
      (∀ x ∈ V.erase v, x ∉ T → G.Adj v x) →
      (∀ W ⊆ V, ∀ w ∈ W, ∀ E : Matrices K G (neighbors G W w),
        Incidence E → residual E t ≤ C) →
      residual D (t + 1) ≤ T.card * C := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro V D hD hv _ hadj _
    rw [cone_residual hD hv (fun x hx => hadj x hx (notMem_empty x)) t, card_empty, zero_mul]
  | insert a T ha ih =>
    intro V D hD hv hT hadj hC
    have haV := mem_erase.mp (hT (mem_insert_self a T))
    let W := V.erase a
    let E := restrict D (erase_subset a V)
    have hvW : v ∈ W := mem_erase.mpr ⟨Ne.symm haV.1, hv⟩
    have hTW : T ⊆ W.erase v := by
      intro x hx
      have he := mem_erase.mp (hT (mem_insert_of_mem hx))
      exact mem_erase.mpr ⟨he.1, mem_erase.mpr ⟨fun h => ha (h ▸ hx), he.2⟩⟩
    have hadjW : ∀ x ∈ W.erase v, x ∉ T → G.Adj v x := by
      intro x hx hxt
      have he := mem_erase.mp hx
      have he' := mem_erase.mp he.2
      exact hadj x (mem_erase.mpr ⟨he.1, he'.2⟩)
        (fun h => (mem_insert.mp h).elim he'.1 hxt)
    have hd := ih W E (restrict_incidence hD _) hvW hTW hadjW
      (fun U hU w hw F hF => hC U (hU.trans (erase_subset a V)) w hw F hF)
    have hl := hC V Subset.rfl a haV.2 (linkMatrices D haV.2) (link_incidence hD haV.2)
    have hr := residual_split hD haV.2 t
    rw [card_insert_of_notMem ha, Nat.add_mul, one_mul]
    change residual E (t + 1) + residual (linkMatrices D haV.2) t ≥
      residual D (t + 1) at hr
    omega

private lemma residual_le_best (t : ℕ) (V : Finset (Fin n)) (D : Matrices K G V)
    (hD : Incidence D) : residual D t ≤ best V.card t := by
  induction t generalizing V with
  | zero => exact (residual_zero_degree D).trans (one_le_best _)
  | succ t ih =>
    classical
    by_cases hV : V.Nonempty
    · obtain ⟨v, hv, hmax⟩ := exists_max_image V (fun v => (neighbors G V v).card) hV
      let m := (neighbors G V v).card
      let T := V \ insert v (neighbors G V v)
      have hT : T ⊆ V.erase v := by
        intro x hx
        have h := mem_sdiff.mp hx
        exact mem_erase.mpr ⟨fun he => h.2 (mem_insert.mpr (Or.inl he)), h.1⟩
      have hadj : ∀ x ∈ V.erase v, x ∉ T → G.Adj v x := by
        intro x hx hxt
        have he := mem_erase.mp hx
        have hn : x ∈ insert v (neighbors G V v) := by
          by_contra h
          exact hxt (mem_sdiff.mpr ⟨he.2, h⟩)
        exact (mem_neighbors.mp ((mem_insert.mp hn).resolve_left he.1)).2
      have hsize : T.card + 1 + m = V.card := by
        have hs : insert v (neighbors G V v) ⊆ V :=
          insert_subset hv (fun x hx => (mem_neighbors.mp hx).1)
        have h := card_sdiff_add_card_eq_card hs
        rw [card_insert_of_notMem (fun hm => G.irrefl (mem_neighbors.mp hm).2)] at h
        change T.card + (m + 1) = V.card at h
        omega
      have hC : ∀ W ⊆ V, ∀ w ∈ W, ∀ E : Matrices K G (neighbors G W w),
          Incidence E → residual E t ≤ best m t := by
        intro W hW w hw E hE
        have hs : neighbors G W w ⊆ neighbors G V w := by
          intro x hx
          have he := mem_neighbors.mp hx
          exact mem_neighbors.mpr ⟨hW he.1, he.2⟩
        have hd := (card_le_card hs).trans (hmax w (hW hw))
        exact (ih _ E hE).trans (best_mono hd)
      exact (erase_bound t (best m t) v T V D hD hv hT hadj hC).trans
        (best_step hsize.le t)
    · have h : V = ∅ := not_nonempty_iff_eq_empty.mp hV
      subst V
      rw [residual_empty]
      exact Nat.zero_le _

open OMA.S_arxiv_2502_21294 in
private def fullEquiv (G : SimpleGraph (Fin n)) (t : ℕ) :
    Face G univ t ≃ Faces G t where
  toFun a := ⟨a.val, a.prop.1, a.prop.2.1⟩
  invFun a := ⟨a.val, a.prop.1, a.prop.2, subset_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

open OMA.S_arxiv_2502_21294 in
private noncomputable def fullMatrices (K : Type u) [Field K] (G : SimpleGraph (Fin n)) :
    Matrices K G univ :=
  fun t => (boundaryMatrix K G t).submatrix (fullEquiv G t) (fullEquiv G (t + 1))

open OMA.S_arxiv_2502_21294 in
private lemma full_incidence : Incidence (fullMatrices K G) := by
  classical
  intro t a b
  change (if a.val ⊆ b.val then
      ∑ v ∈ b.val.filter (fun v => v ∉ a.val),
        (-1 : K) ^ (b.val.filter (fun w => w < v)).card
    else 0) ≠ 0 ↔ a.val ⊆ b.val
  by_cases h : a.val ⊆ b.val
  · have hc := card_sdiff_add_card_eq_card h
    rw [a.prop.1, b.prop.1] at hc
    obtain ⟨v, hv⟩ := card_eq_one.mp (show (b.val \ a.val).card = 1 by omega)
    have he : b.val.filter (fun v => v ∉ a.val) = b.val \ a.val := by
      ext x
      simp
    rw [if_pos h, he, hv, sum_singleton]
    exact ⟨fun _ => h, fun _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)⟩
  · simp [h]

open OMA.S_arxiv_2502_21294 in
private lemma full_residual (K : Type u) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    reducedBetti K G k = residual (fullMatrices K G) (k + 1) := by
  classical
  let (t : ℕ) : Fintype (Faces G t) := Fintype.ofFinite _
  have hr (t : ℕ) : (fullMatrices K G t).rank = (boundaryMatrix K G t).rank :=
    Matrix.rank_submatrix _ (fullEquiv G t) (fullEquiv G (t + 1))
  unfold reducedBetti residual
  rw [downRank, hr, hr, Nat.card_congr (fullEquiv G (k + 1))]

open OMA.S_arxiv_2502_21294 in
lemma sharp_bound (K : Type u) [Field K] {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    reducedBetti K G k ≤
      ((n + k) / (k + 1) - 1) ^ (n % (k + 1)) *
        (n / (k + 1) - 1) ^ ((k + 1) - n % (k + 1)) := by
  classical
  rw [full_residual]
  have h := residual_le_best (k + 1) univ (fullMatrices K G) full_incidence
  rw [card_univ, Fintype.card_fin] at h
  exact h.trans (best_formula n k)

end Proof_S_arxiv_2502_21294

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_21294.main := by
  intro K _ n _ G k
  exact Proof_S_arxiv_2502_21294.sharp_bound K G k
