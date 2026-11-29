import OMAStatements.S_oeis_a389539

namespace Proof_S_oeis_a389539

open OMA.S_oeis_a389539
open Finset
open scoped BigOperators

private abbrev Brick := ℤ × ℤ
-- The two layers of the integer lattice give the two vertex colors.
-- An edge changes exactly one coordinate by one.
private abbrev Coords := Fin 3 → ℤ
private def ht (x : Coords) : ℤ := ∑ i, x i
private abbrev V := {x : Coords // ht x = 0 ∨ ht x = 1}

private def coords (v : Brick) : Coords :=
  ![((v.1 + v.2) % 2 - v.2 - v.1) / 2,
    ((v.1 + v.2) % 2 - v.2 + v.1) / 2, v.2]

private theorem ht_coords (v : Brick) : ht (coords v) = (v.1 + v.2) % 2 := by
  simp [ht, coords, Fin.sum_univ_three]
  omega

private def toV (v : Brick) : V :=
  ⟨coords v, by have h := ht_coords v; omega⟩

private def toBrick (v : V) : Brick := (v.1 1 - v.1 0, v.1 2)

private theorem toBrick_toV (v : Brick) : toBrick (toV v) = v := by
  apply Prod.ext
  · simp [toBrick, toV, coords]
    omega
  · rfl

private theorem toV_toBrick (v : V) : toV (toBrick v) = v := by
  obtain ⟨x, hx⟩ := v
  simp only [ht, Fin.sum_univ_three] at hx
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [toV, toBrick, coords] <;> omega

private def equiv : Brick ≃ V :=
  ⟨toV, toBrick, toBrick_toV, toV_toBrick⟩

private def nb (v : V) (i : Fin 3) : V :=
  ⟨fun j => v.1 j + if i = j then 1 - 2 * ht v.1 else 0, by
    have h : ht (fun j => v.1 j + if i = j then 1 - 2 * ht v.1 else 0) =
        1 - ht v.1 := by
      simp [ht, Finset.sum_add_distrib]
      omega
    rw [h]
    rcases v.2 with h0 | h1 <;> omega⟩

private theorem nb_apply (v : V) (i j : Fin 3) :
    (nb v i).1 j = v.1 j + if i = j then 1 - 2 * ht v.1 else 0 := rfl

private theorem ht_nb (v : V) (i : Fin 3) : ht (nb v i).1 = 1 - ht v.1 := by
  simp [ht, nb, Finset.sum_add_distrib]
  omega

private theorem nb_nb (v : V) (i : Fin 3) : nb (nb v i) i = v := by
  apply Subtype.ext
  funext j
  rw [nb_apply, ht_nb, nb_apply]
  split <;> omega

private theorem nb_ne (v : V) (i : Fin 3) : nb v i ≠ v := by
  intro h
  have h' := ht_nb v i
  rw [h] at h'
  omega

private theorem nb_inj (v : V) : Function.Injective (nb v) := by
  intro i j h
  by_contra hne
  have he := congrArg (fun w : V => w.1 i) h
  rw [nb_apply, nb_apply, if_pos rfl, if_neg (Ne.symm hne)] at he
  omega

private theorem adj_iff (v w : Brick) :
    Adj v w ↔ ∃ i, equiv w = nb (equiv v) i := by
  obtain ⟨x,y⟩ := v
  obtain ⟨a,b⟩ := w
  have ed : Even (x + y) ↔ (x + y) % 2 = 0 := Int.even_iff
  have ed' : Even (a + b) ↔ (a + b) % 2 = 0 := Int.even_iff
  change Adj (x,y) (a,b) ↔ ∃ i, toV (a,b) = nb (toV (x,y)) i
  have hh : ht (toV (x,y)).1 = (x+y)%2 := ht_coords _
  constructor
  · intro h
    simp only [Adj, ed, ed'] at h
    rcases h with ⟨h, hr | hl⟩ | ⟨h, ⟨hu, he⟩ | ⟨hd, he⟩⟩
    · by_cases hp : (x+y)%2 = 0
      · refine ⟨1, Subtype.ext (funext ?_)⟩
        intro i
        fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
      · refine ⟨0, Subtype.ext (funext ?_)⟩
        intro i
        fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
    · by_cases hp : (x+y)%2 = 0
      · refine ⟨0, Subtype.ext (funext ?_)⟩
        intro i
        fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
      · refine ⟨1, Subtype.ext (funext ?_)⟩
        intro i
        fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
    · refine ⟨2, Subtype.ext (funext ?_)⟩
      intro i
      fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
    · refine ⟨2, Subtype.ext (funext ?_)⟩
      intro i
      fin_cases i <;> simp only [nb_apply, hh] <;> simp [toV, coords] <;> omega
  · rintro ⟨i,h⟩
    have hp := congrArg toBrick h
    rw [toBrick_toV] at hp
    simp only [Adj, ed, ed']
    fin_cases i <;>
      have hx := congrArg Prod.fst hp <;>
      have hy := congrArg Prod.snd hp <;>
      simp only [toBrick, nb_apply, hh] at hx hy <;>
      simp [toV, coords] at hx hy <;> omega

private theorem enclosed_finite (S : Finset Brick) : {v | Enclosed S v}.Finite := by
  classical
  by_cases hS : S.Nonempty
  · let xs := S.image Prod.fst
    let ys := S.image Prod.snd
    have hx : xs.Nonempty := hS.image _
    have hy : ys.Nonempty := hS.image _
    let a := xs.min' hx
    let b := xs.max' hx
    let c := ys.min' hy
    let d := ys.max' hy
    have bounds (v : Brick) (hv : v ∈ S) :
        a ≤ v.1 ∧ v.1 ≤ b ∧ c ≤ v.2 ∧ v.2 ≤ d :=
      ⟨Finset.min'_le _ _ (mem_image_of_mem _ hv), Finset.le_max' _ _ (mem_image_of_mem _ hv),
       Finset.min'_le _ _ (mem_image_of_mem _ hv), Finset.le_max' _ _ (mem_image_of_mem _ hv)⟩
    refine ((Finset.Icc a b ×ˢ Finset.Icc c d).finite_toSet).subset ?_
    intro v hv
    change Enclosed S v at hv
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    by_contra h
    have esc : (∀ k : ℕ, ((v.1 + k, v.2) : Brick) ∉ S) ∨
        (∀ k : ℕ, ((v.1 - k, v.2) : Brick) ∉ S) := by
      rcases lt_or_ge b v.1 with hb | hb
      · exact Or.inl (fun k hk => by have := (bounds _ hk).2.1; omega)
      rcases lt_or_ge v.1 a with ha | ha
      · exact Or.inr (fun k hk => by have := (bounds _ hk).1; omega)
      exact Or.inl (fun k hk => by have := (bounds _ hk).2.2; omega)
    have ray (s : ℤ) (hs : s = 1 ∨ s = -1)
        (avoid : ∀ k : ℕ, ((v.1 + s * k, v.2) : Brick) ∉ S) : False := by
      have f (k : ℕ) :
          Relation.ReflTransGen (fun p q => Adj p q ∧ q ∉ S) v (v.1 + s * k, v.2) := by
        induction k with
        | zero => simpa using (Relation.ReflTransGen.refl (r := fun p q => Adj p q ∧ q ∉ S) (a := v))
        | succ k ih =>
          refine ih.tail ⟨Or.inl ⟨rfl, ?_⟩, avoid _⟩
          rcases hs with rfl | rfl <;> simp <;> omega
      rcases hv with hm | hf
      · exact avoid 0 (by simpa using hm)
      · apply (Set.infinite_range_of_injective (f := fun k : ℕ => ((v.1 + s*k, v.2) : Brick)) ?_)
          (hf.subset ?_)
        · intro i j hij
          have he := congrArg Prod.fst hij
          rcases hs with rfl | rfl <;> simp at he <;> omega
        · rintro _ ⟨k, rfl⟩
          exact f k
    rcases esc with hp | hm
    · exact ray 1 (Or.inl rfl) (by simpa using hp)
    · exact ray (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hm)
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [h0]
    apply Set.finite_empty.subset
    intro v hv
    rcases hv with hm | hf
    · simp at hm
    · have f (k : ℕ) :
          Relation.ReflTransGen (fun p q => Adj p q ∧ q ∉ (∅ : Finset Brick)) v (v.1 + k, v.2) := by
        induction k with
        | zero => simpa using (Relation.ReflTransGen.refl
            (r := fun p q => Adj p q ∧ q ∉ (∅ : Finset Brick)) (a := v))
        | succ k ih => exact ih.tail ⟨Or.inl ⟨rfl, Or.inl (by push_cast; ring)⟩, by simp⟩
      exact (Set.infinite_range_of_injective (f := fun k : ℕ => ((v.1+k, v.2) : Brick))
        (fun i j hij => by have := congrArg Prod.fst hij; simp at this; omega))
        (hf.subset (by rintro _ ⟨k,rfl⟩; exact f k))


private def graphEdges (T : Finset V) : Finset (V × Fin 3) :=
  (T ×ˢ univ).filter fun p => ht p.1.1 = 0 ∧ nb p.1 p.2 ∈ T

private def val (T : Finset V) : ℤ := (graphEdges T).card

private def edgeAt (v : V) (i : Fin 3) : V × Fin 3 :=
  (if ht v.1 = 0 then v else nb v i, i)

private theorem edgeAt_mem {T : Finset V} (v : V) (i : Fin 3) :
    edgeAt v i ∈ graphEdges T ↔ v ∈ T ∧ nb v i ∈ T := by
  rcases v.2 with h | h
  · simp [edgeAt, graphEdges, h]
  · simp [edgeAt, graphEdges, h, nb_nb, ht_nb, and_comm]

private def deg (T : Finset V) (v : V) : ℕ := (univ.filter fun i => nb v i ∈ T).card

private def boundary (T : Finset V) : Finset V :=
  T.filter fun v => ∃ i, nb v i ∉ T

private theorem mem_boundary {T : Finset V} {v : V} :
    v ∈ boundary T ↔ v ∈ T ∧ deg T v < 3 := by
  simp only [boundary, mem_filter, deg]
  have hcard : (univ : Finset (Fin 3)).card = 3 := by simp
  constructor
  · rintro ⟨hv,i,hi⟩
    have hsub : (univ.filter fun j => nb v j ∈ T) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro he
      have hm : i ∈ univ.filter (fun j => nb v j ∈ T) := by rw [he]; exact mem_univ i
      exact hi (mem_filter.mp hm).2
    exact ⟨hv,(card_lt_card hsub).trans_le hcard.le⟩
  · rintro ⟨hv, hd⟩
    refine ⟨hv,?_⟩
    by_contra! hn
    have he : (univ.filter fun j => nb v j ∈ T) = univ := by ext j; simp [hn]
    rw [he,hcard] at hd
    exact (lt_irrefl _) hd

private theorem deg_le (T : Finset V) (v : V) : deg T v ≤ 3 := by
  unfold deg
  calc
    _ ≤ (univ : Finset (Fin 3)).card := card_filter_le _ _
    _ = 3 := by simp

private theorem val_insert {T : Finset V} {v : V} (hv : v ∉ T) :
    val (insert v T) = val T + deg T v := by
  classical
  let J := univ.filter fun i => nb v i ∈ T
  have h :
      graphEdges (insert v T) = graphEdges T ∪ J.image (edgeAt v) := by
    ext ⟨w,i⟩
    have ht_mem : (w,i) ∈ graphEdges T ↔ w ∈ T ∧ ht w.1 = 0 ∧ nb w i ∈ T := by
      simp [graphEdges]
    simp only [mem_union, ht_mem, mem_image, J, mem_filter, mem_univ, true_and]
    simp only [graphEdges, mem_filter, mem_product, mem_univ, and_true, mem_insert]
    constructor
    · rintro ⟨hw | hw, h0, hn | hn⟩
      · subst w
        exact (nb_ne _ _ hn).elim
      · subst w
        exact Or.inr ⟨i, hn, by simp [edgeAt, h0]⟩
      · right
        refine ⟨i, ?_, ?_⟩
        · rwa [← hn, nb_nb]
        · have h1 := ht_nb w i
          rw [hn,h0] at h1
          have hne : ht v.1 ≠ 0 := by omega
          simp [edgeAt, ← hn, ht_nb, h0, nb_nb]
      · exact Or.inl ⟨hw,h0,hn⟩
    · rintro (⟨hw,h0,hn⟩ | ⟨j,hj,he⟩)
      · exact ⟨Or.inr hw,h0,Or.inr hn⟩
      · have hp := (edgeAt_mem (T := insert v T) v j).2
          (by simp [hj])
        rw [he] at hp
        simpa only [graphEdges, mem_filter, mem_product, mem_univ, and_true, mem_insert] using hp
  have hd : Disjoint (graphEdges T) (J.image (edgeAt v)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, _,rfl⟩ := mem_image.mp hp'
    exact hv ((edgeAt_mem v i).mp hp).1
  unfold val
  rw [h, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective]
  · simp [deg, J]
  · exact fun a b hab => congrArg Prod.snd hab

private theorem deg_erase (T : Finset V) (v : V) : deg (T.erase v) v = deg T v := by
  unfold deg
  congr 1
  ext i
  simp [nb_ne]

private theorem val_erase {T : Finset V} {v : V} (hv : v ∈ T) :
    val T = val (T.erase v) + deg T v := by
  have h := val_insert (T := T.erase v) (v := v) (notMem_erase _ _)
  rwa [Finset.insert_erase hv, deg_erase] at h

private theorem boundary_erase {T : Finset V} {v : V} (hv : v ∈ T)
    (hd : deg T v ≤ 1) : (boundary (T.erase v)).card ≤ (boundary T).card := by
  classical
  let J := univ.filter fun i => nb v i ∈ T
  have hsub : boundary (T.erase v) ⊆ (boundary T).erase v ∪ J.image (nb v) := by
    intro w hw
    simp only [boundary, mem_filter, mem_erase] at hw
    obtain ⟨⟨hvw,hwt⟩,i,hi⟩ := hw
    rw [mem_union]
    by_cases hn : nb w i ∈ T
    · right
      have he : nb w i = v := by simpa [mem_erase, hn] using hi
      refine mem_image.mpr ⟨i, by simp [J, ← he, nb_nb, hwt], ?_⟩
      rw [← he, nb_nb]
    · exact Or.inl (mem_erase.mpr ⟨hvw, mem_filter.mpr ⟨hwt,i,hn⟩⟩)
  have hcard := card_le_card hsub
  have hu := card_union_le (s := (boundary T).erase v) (t := J.image (nb v))
  have hb : v ∈ boundary T := mem_boundary.mpr ⟨hv, by omega⟩
  rw [card_erase_of_mem hb] at hu
  have hj : (J.image (nb v)).card = deg T v :=
    card_image_of_injective _ (nb_inj v)
  have hp : 0 < (boundary T).card := card_pos.mpr ⟨v,hb⟩
  omega

private def incidences (T : Finset V) : Finset (V × Fin 3) :=
  (T ×ˢ univ).filter fun p => nb p.1 p.2 ∈ T

private theorem incidences_card (T : Finset V) :
    (incidences T).card = 2 * (graphEdges T).card := by
  classical
  rw [Nat.mul_comm 2, ← Fintype.card_bool, ← card_univ, ← card_product]
  exact Finset.card_bij (fun p _ => (edgeAt p.1 p.2, decide (ht p.1.1 = 0)))
    (by intro ⟨v,i⟩ h; simp [incidences, edgeAt_mem] at h ⊢; exact ⟨h,em _⟩)
    (by
      intro ⟨v,i⟩ hv ⟨w,j⟩ hw h
      have h₁ := congrArg (fun p : (V × Fin 3) × Bool => p.1.2) h
      change i = j at h₁
      subst j
      have h₂ := congrArg Prod.snd h
      have h₃ := congrArg (fun p : (V × Fin 3) × Bool => p.1.1) h
      change (edgeAt v i).1 = (edgeAt w i).1 at h₃
      by_cases h0 : ht v.1 = 0
      · have h1 : ht w.1 = 0 := by simpa [h0] using h₂.symm
        simpa [edgeAt, h0, h1] using h₃
      · have h1 : ht w.1 ≠ 0 := by simpa [h0] using h₂.symm
        have he : nb v i = nb w i := by simpa [edgeAt, h0, h1] using h₃
        simpa [nb_nb] using congrArg (fun v => nb v i) he)
    (by
      rintro ⟨⟨v,i⟩, b⟩ h
      have hp : v ∈ T ∧ ht v.1 = 0 ∧ nb v i ∈ T := by
        simpa [graphEdges] using (mem_product.mp h).1
      cases b
      · refine ⟨(nb v i,i), by simp [incidences, nb_nb, hp], ?_⟩
        simp [edgeAt, ht_nb, hp, nb_nb]
      · exact ⟨(v,i), by simp [incidences, hp], by simp [edgeAt, hp]⟩)

private def defect (T : Finset V) : ℤ := 3 * T.card - 2 * val T

private theorem defect_eq (T : Finset V) :
    defect T = ((T ×ˢ (univ : Finset (Fin 3))).filter fun p => nb p.1 p.2 ∉ T).card := by
  have h := card_filter_add_card_filter_not (s := T ×ˢ (univ : Finset (Fin 3)))
    (fun p => nb p.1 p.2 ∈ T)
  change (incidences T).card + _ = _ at h
  rw [incidences_card, card_product] at h
  simp only [card_univ, Fintype.card_fin] at h
  unfold defect val
  omega

private theorem defect_sum (T : Finset V) :
    defect T = ∑ v ∈ T, ((3 : ℤ) - deg T v) := by
  rw [defect_eq]
  have hf := card_eq_sum_card_fiberwise
    (s := (T ×ˢ (univ : Finset (Fin 3))).filter fun p => nb p.1 p.2 ∉ T)
    (t := T) (f := Prod.fst) (by
      intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1)
  rw [hf, Nat.cast_sum]
  apply sum_congr rfl
  intro v hv
  have hp : ((T ×ˢ (univ : Finset (Fin 3))).filter fun p => nb p.1 p.2 ∉ T).filter
      (fun p => p.1 = v) = (univ.filter fun i => nb v i ∉ T).image (v, ·) := by
    ext ⟨w,i⟩
    constructor
    · simp only [mem_filter, mem_product, mem_univ, and_true, true_and, mem_image]
      rintro ⟨⟨_,hi⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
    · simp only [mem_filter, mem_product, mem_univ, and_true, true_and, mem_image]
      rintro ⟨j,hj,he⟩
      cases he
      exact ⟨⟨hv,hj⟩,rfl⟩
  rw [hp, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (fun i => nb v i ∈ T)
  change deg T v + _ = _ at hh
  simp only [card_univ, Fintype.card_fin] at hh
  omega


private theorem triple_ht (x : Coords) (i : Fin 3) :
    ht x = x i + x (i + 1) + x (i + 2) := by
  fin_cases i <;> simp [ht, Fin.sum_univ_three] <;> omega

-- When one coordinate is held fixed, the other two trace a zigzag path.
-- This label numbers the vertices along that path consecutively.
private def rowLabel (i : Fin 3) (v : V) : ℤ := 2 * v.1 (i + 1) - ht v.1

private def rowNext (i : Fin 3) (v : V) : V :=
  nb v (if ht v.1 = 0 then i+1 else i+2)

private theorem rowNext_coord (i : Fin 3) (v : V) :
    (rowNext i v).1 i = v.1 i := by
  unfold rowNext
  rw [nb_apply]
  have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
  have h₂ : i + 2 ≠ i := by fin_cases i <;> decide
  split
  · simp [h₁]
  · simp [h₂]

private theorem rowNext_label (i : Fin 3) (v : V) :
    rowLabel i (rowNext i v) = rowLabel i v + 1 := by
  unfold rowLabel rowNext
  rw [ht_nb, nb_apply]
  have hd : i+2 ≠ i+1 := by fin_cases i <;> decide
  rcases v.2 with h | h <;> simp [h,hd] <;> omega

private theorem rowLabel_inj (i : Fin 3) {v w : V}
    (h₁ : v.1 i = w.1 i) (h₂ : rowLabel i v = rowLabel i w) : v = w := by
  have hv := v.2
  have hw := w.2
  unfold rowLabel at h₂
  have hh : ht v.1 = ht w.1 := by omega
  have hj : v.1 (i+1) = w.1 (i+1) := by omega
  rw [triple_ht _ i, triple_ht _ i] at hh
  have hk : v.1 (i+2) = w.1 (i+2) := by omega
  apply Subtype.ext
  funext j
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact hj | exact hk

private def span (T : Finset V) (i : Fin 3) : Finset ℤ := T.image (fun v => v.1 i)

private def rowEnds (T : Finset V) (i : Fin 3) : Finset V :=
  T.filter (fun v => rowNext i v ∉ T)

private theorem ends_surj (T : Finset V) (i : Fin 3) :
    span (rowEnds T i) i = span T i := by
  apply subset_antisymm (image_subset_image (filter_subset _ _))
  intro a ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  let R := (T.filter (fun w => w.1 i = v.1 i)).image (rowLabel i)
  have hr : R.Nonempty := ⟨rowLabel i v, mem_image_of_mem _ (by simp [hv])⟩
  obtain ⟨w, hw, he⟩ := mem_image.mp (max'_mem R hr)
  obtain ⟨hw,hwi⟩ := mem_filter.mp hw
  apply mem_image.mpr
  refine ⟨w,mem_filter.mpr ⟨hw,?_⟩,hwi⟩
  intro hn
  have hm : rowLabel i (rowNext i w) ∈ R := by
    apply mem_image_of_mem
    simp [hn, rowNext_coord, hwi]
  have hb : rowLabel i (rowNext i w) ≤ R.max' hr := le_max' R _ hm
  rw [rowNext_label,he] at hb
  omega

private theorem ends_ge (T : Finset V) (i : Fin 3) :
    (span T i).card ≤ (rowEnds T i).card := by
  rw [← ends_surj T i]
  exact card_image_le

private theorem ends_eq (T : Finset V) (i : Fin 3)
    (conv : ∀ v ∈ T, ∀ w ∈ T, v.1 i = w.1 i →
        rowLabel i v < rowLabel i w → rowNext i v ∈ T) :
    (rowEnds T i).card = (span T i).card := by
  rw [← ends_surj T i]
  symm
  unfold span
  rw [card_image_iff]
  intro v hv w hw he
  obtain ⟨hv,hvs⟩ := mem_filter.mp hv
  obtain ⟨hw,hws⟩ := mem_filter.mp hw
  apply rowLabel_inj i he
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact hvs (conv v hv w hw he h)
  · exact hws (conv w hw v hv he.symm h)

private theorem defect_ends (T : Finset V) :
    defect T = ∑ i : Fin 3, ((rowEnds T i).card : ℤ) := by
  rw [defect_eq, ← Nat.cast_sum]
  congr 1
  have h : ((T ×ˢ (univ : Finset (Fin 3))).filter fun p => rowNext p.2 p.1 ∉ T).card =
      ∑ i : Fin 3, (rowEnds T i).card := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin 3))) (f := Prod.snd) (by simp)]
    apply sum_congr rfl
    intro i hi
    exact Finset.card_bij (fun p _ => p.1)
      (by rintro ⟨v,j⟩ h; simp [rowEnds] at h ⊢; aesop)
      (by rintro ⟨v,j⟩ h ⟨w,k⟩ h' he; simp at h h' he; aesop)
      (by intro v h; exact ⟨(v,i), by simpa [rowEnds] using h, rfl⟩)
  rw [← h]
  exact Finset.card_bij
    (fun p _ => (p.1, if ht p.1.1 = 0 then p.2-1 else p.2-2))
    (by
      rintro ⟨v,i⟩ h
      simp only [mem_filter, mem_product, mem_univ, and_true] at h ⊢
      refine ⟨h.1,?_⟩
      by_cases h0 : ht v.1 = 0 <;> simpa [rowNext,h0] using h.2)
    (by
      rintro ⟨v,i⟩ _ ⟨w,j⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, by split at h <;> exact sub_left_inj.mp h⟩)
    (by
      rintro ⟨v,i⟩ h
      refine ⟨(v, if ht v.1 = 0 then i+1 else i+2), ?_, ?_⟩
      · simp only [mem_filter,mem_product,mem_univ,and_true] at h ⊢
        exact h
      · simp only [Prod.mk.injEq, true_and]
        split <;> simp)

private noncomputable def hull (l u : Coords) : Finset V :=
  ((Icc l u).filter (fun x => ht x = 0 ∨ ht x = 1)).attach.map
    ⟨fun x => ⟨x.1, ((mem_filter (p := fun x => ht x = 0 ∨ ht x = 1)).mp x.2).2⟩,
      by intro a b h; exact Subtype.ext (congrArg (fun z : V => z.1) h)⟩

private theorem mem_hull (l u : Coords) (v : V) :
    v ∈ hull l u ↔ ∀ i, l i ≤ v.1 i ∧ v.1 i ≤ u i := by
  simp only [hull, mem_map, mem_attach, true_and]
  constructor
  · rintro ⟨w,h⟩
    have hb := mem_Icc.mp (mem_filter.mp w.2).1
    rw [← h]
    exact fun i => ⟨hb.1 i,hb.2 i⟩
  · intro h
    exact ⟨⟨v.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨fun i => (h i).1, fun i => (h i).2⟩,v.2⟩⟩,rfl⟩

private theorem row_bounds (i : Fin 3) (v : V) :
    v.1 (i+1) = (rowLabel i v+1)/2 ∧
    v.1 (i+2) = -v.1 i - rowLabel i v / 2 := by
  have hh := triple_ht v.1 i
  have hv := v.2
  unfold rowLabel
  omega

private theorem hull_row_conv (l u : Coords) (i : Fin 3)
    (v : V) (hv : v ∈ hull l u) (w : V) (hw : w ∈ hull l u)
    (h : v.1 i = w.1 i) (h' : rowLabel i v < rowLabel i w) :
    rowNext i v ∈ hull l u := by
  rw [mem_hull] at hv hw ⊢
  have ha := row_bounds i v
  have hb := row_bounds i w
  have hc := row_bounds i (rowNext i v)
  rw [rowNext_coord, rowNext_label] at hc
  have hi := rowNext_coord i v
  have h₀ := hv i
  have h₁ := hv (i+1)
  have h₂ := hv (i+2)
  have h₃ := hw (i+1)
  have h₄ := hw (i+2)
  intro j
  have he : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
  rcases he with rfl | rfl | rfl
  all_goals omega

private theorem defect_hull (l u : Coords) :
    defect (hull l u) = ∑ i : Fin 3, ((span (hull l u) i).card : ℤ) := by
  rw [defect_ends]
  apply sum_congr rfl
  intro i _
  rw [ends_eq _ _ (hull_row_conv l u i)]


private def walkIn (T : Finset V) (v w : V) : Prop :=
  Relation.ReflTransGen (fun x y => y ∈ T ∧ ∃ i, nb x i = y) v w

private theorem hull_walk (l u : Coords) (v w : V)
    (hv : v ∈ hull l u) (hw : w ∈ hull l u) : walkIn (hull l u) v w := by
  let dist (x : V) := ∑ i, (x.1 i - w.1 i).natAbs
  induction hn : dist v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases he : v = w
    · subst w
      exact .refl
    let d := 1 - 2 * ht v.1
    have hr : (d = 1 ∧ ht v.1 = 0) ∨ (d = -1 ∧ ht v.1 = 1) := by
      rcases v.2 with h|h <;> simp [d,h]
    have hi : ∃ i, (d = 1 ∧ v.1 i < w.1 i) ∨ (d = -1 ∧ w.1 i < v.1 i) := by
      by_contra! hb
      have hne : ∃ j, v.1 j ≠ w.1 j := by
        by_contra! hh
        exact he (Subtype.ext (funext hh))
      obtain ⟨j,hj⟩ := hne
      have ha := triple_ht v.1 j
      have hb' := triple_ht w.1 j
      have h₁ := hb j
      have h₂ := hb (j+1)
      have h₃ := hb (j+2)
      have h₄ := w.2
      omega
    obtain ⟨i,hi⟩ := hi
    have hs : nb v i ∈ hull l u := by
      rw [mem_hull] at hv hw ⊢
      intro j
      have hvj := hv j
      have hwj := hw j
      rw [nb_apply]
      change l j ≤ v.1 j + (if i = j then d else 0) ∧ _ at *
      split
      · subst j
        omega
      · omega
    have hlt : dist (nb v i) < dist v := by
      have h₁ : (∑ j, ((nb v i).1 j-w.1 j).natAbs) =
          ((nb v i).1 i-w.1 i).natAbs + ∑ j ∈ univ.erase i, (v.1 j-w.1 j).natAbs := by
        rw [← add_sum_erase _ _ (mem_univ i)]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [nb_apply, if_neg (Ne.symm (ne_of_mem_erase hj)), add_zero]
      have h₂ := add_sum_erase (univ : Finset (Fin 3))
        (fun j => (v.1 j-w.1 j).natAbs) (mem_univ i)
      dsimp [dist]
      rw [h₁, ← h₂, nb_apply, if_pos rfl]
      change (v.1 i + d - w.1 i).natAbs + _ < _
      omega
    exact (ih _ (by omega) (nb v i) hs rfl).head ⟨hs,i,rfl⟩

private theorem hull_cut (l u : Coords) {T : Finset V}
    (hT : T ⊂ hull l u) (hne : T.Nonempty) :
    ∃ v ∈ T, ∃ i, nb v i ∈ hull l u ∧ nb v i ∉ T := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨w,hw,hwn⟩ := exists_of_ssubset hT
  have hpath := hull_walk l u v w (hT.subset hv) hw
  have h (w' : V) (hp : walkIn (hull l u) v w') :
      w' ∈ T ∨ ∃ v ∈ T, ∃ i, nb v i ∈ hull l u ∧ nb v i ∉ T := by
    induction hp with
    | refl => exact Or.inl hv
    | @tail a b _ hstep ih =>
      rcases ih with ha | hb
      · by_cases hbt : b ∈ T
        · exact Or.inl hbt
        · obtain ⟨hb,i,rfl⟩ := hstep
          exact Or.inr ⟨a,ha,i,hb,hbt⟩
      · exact Or.inr hb
  exact (h w hpath).resolve_left hwn

private theorem val_sub_card_le_hull (l u : Coords) {T : Finset V}
    (hT : T ⊆ hull l u) (hne : T.Nonempty) :
    val T - T.card ≤ val (hull l u) - (hull l u).card := by
  induction hn : (hull l u).card - T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases eq_or_ssubset_of_subset hT with he | hs
    · simp [he]
    obtain ⟨v,hv,i,hi,hnot⟩ := hull_cut l u hs hne
    have hsub := insert_subset hi hT
    have hc := card_insert_of_notMem hnot
    have hlt := card_lt_card hs
    have hval := val_insert hnot
    have hpos : 0 < deg T (nb v i) := card_pos.mpr ⟨i, by simp [nb_nb, hv]⟩
    have he := ih _ (by omega) (T := insert (nb v i) T) hsub
      (⟨nb v i,mem_insert_self _ _⟩) rfl
    omega

private def mkV (a b h : ℤ) (hh : h = 0 ∨ h = 1) : V :=
  ⟨![a,b,h-a-b], by simpa [ht,Fin.sum_univ_three, show a+b+(h-a-b)=h by ring]⟩

private theorem ht_mkV (a b h : ℤ) (hh : h = 0 ∨ h = 1) :
    ht (mkV a b h hh).1 = h := by simp [mkV,ht,Fin.sum_univ_three]

private noncomputable def cross (l u : Coords) : Finset (ℤ × ℤ) :=
  (Ico (l 0) (u 0) ×ˢ Icc (l 1) (u 1)).filter
    fun p => l 2 ≤ -p.1-p.2 ∧ -p.1-p.2 ≤ u 2

private theorem cross_iff (l u : Coords) (p : ℤ × ℤ) :
    p ∈ cross l u ↔ l 0 ≤ p.1 ∧ p.1 < u 0 ∧
      l 1 ≤ p.2 ∧ p.2 ≤ u 1 ∧ l 2 ≤ -p.1-p.2 ∧ -p.1-p.2 ≤ u 2 := by
  simp [cross, and_assoc]

private theorem hull_edge_zero (l u : Coords) (v : V) (h : ht v.1 = 0) :
    v ∈ hull l u ∧ nb v 0 ∈ hull l u ↔ (v.1 0,v.1 1) ∈ cross l u := by
  rw [mem_hull, mem_hull, cross_iff]
  have he := triple_ht v.1 0
  change ht v.1 = v.1 0 + v.1 1 + v.1 2 at he
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, and_true]
  change ((l 0 ≤ v.1 0 ∧ v.1 0 ≤ u 0) ∧ (l 1 ≤ v.1 1 ∧ v.1 1 ≤ u 1) ∧
    (l 2 ≤ v.1 2 ∧ v.1 2 ≤ u 2)) ∧
    ((l 0 ≤ (nb v 0).1 0 ∧ (nb v 0).1 0 ≤ u 0) ∧
      (l 1 ≤ (nb v 0).1 1 ∧ (nb v 0).1 1 ≤ u 1) ∧
      (l 2 ≤ (nb v 0).1 2 ∧ (nb v 0).1 2 ≤ u 2)) ↔ _
  simp only [nb_apply, h]
  norm_num
  omega

private theorem val_hull_components (l u : Coords) :
    val (hull l u) = (hull l u).card - ((span (hull l u) 0).card : ℤ) + (cross l u).card := by
  let T := hull l u
  let X := (graphEdges T).filter (fun p => p.2 = 0)
  let Y := (graphEdges T).filter (fun p => p.2 ≠ 0)
  have hXY : X.card + Y.card = (graphEdges T).card :=
    card_filter_add_card_filter_not _
  have hx : X.card = (cross l u).card := by
    apply Finset.card_bij (fun p _ => (p.1.1 0,p.1.1 1))
    · rintro ⟨v,i⟩ h
      simp [X, graphEdges] at h
      obtain ⟨⟨hv,h0,hn⟩,rfl⟩ := h
      exact (hull_edge_zero l u v h0).mp ⟨hv,hn⟩
    · rintro ⟨v,i⟩ hv ⟨w,j⟩ hw he
      simp [X, graphEdges] at hv hw
      obtain ⟨⟨_,h0,_⟩,rfl⟩ := hv
      obtain ⟨⟨_,h1,_⟩,rfl⟩ := hw
      simp only [Prod.mk.injEq, and_true] at he ⊢
      apply rowLabel_inj 0 he.1
      simp [rowLabel, h0, h1, he.2]
    · rintro ⟨a,b⟩ h
      let v := mkV a b 0 (Or.inl rfl)
      have h0 : ht v.1 = 0 := ht_mkV ..
      have ⟨hv, hn⟩ := (hull_edge_zero l u v h0).mpr h
      exact ⟨(v,0),by simp [X,T,graphEdges,hv,h0,hn],rfl⟩
  have hy : Y.card = (T.filter (fun v => rowNext 0 v ∈ T)).card := by
    symm
    let dir (v : V) : Fin 3 := if ht v.1 = 0 then 1 else 2
    apply Finset.card_bij (fun v _ => edgeAt v (dir v))
    · intro v hv
      have hh : edgeAt v (dir v) ∈ graphEdges T := (edgeAt_mem v (dir v)).mpr (mem_filter.mp hv)
      exact mem_filter.mpr ⟨hh, by simp [edgeAt, dir]; split <;> decide⟩
    · intro v hv w hw h
      have h' := congrArg Prod.snd h
      change dir v = dir w at h'
      by_cases h0 : ht v.1 = 0 <;> by_cases h1 : ht w.1 = 0
      all_goals simp [dir, h0, h1] at h'
      · simpa [edgeAt,h0,h1] using congrArg Prod.fst h
      · have he : nb v 2 = nb w 2 := by
          simpa [dir,edgeAt,h0,h1] using congrArg Prod.fst h
        simpa [nb_nb] using congrArg (fun x => nb x 2) he
    · rintro ⟨v,i⟩ hv
      have hh : v ∈ T ∧ ht v.1 = 0 ∧ nb v i ∈ T ∧ i ≠ 0 := by
        simpa [Y,graphEdges,and_assoc] using hv
      fin_cases i <;> dsimp at hh
      · exact (hh.2.2.2 rfl).elim
      · exact ⟨v, by simp [rowNext,hh.1,hh.2.1, show nb v 1 ∈ T from hh.2.2.1], by simp [edgeAt,dir,hh]⟩
      · exact ⟨nb v 2, by simp [rowNext, ht_nb, hh.1,hh.2.1, show nb v 2 ∈ T from hh.2.2.1,nb_nb],
               by simp [edgeAt,dir,ht_nb,hh,nb_nb]⟩
  have hf := card_filter_add_card_filter_not (s := T) (fun v => rowNext 0 v ∈ T)
  change _ + (rowEnds T 0).card = _ at hf
  have ht' : (rowEnds T 0).card = (span T 0).card := ends_eq _ _ (hull_row_conv l u 0)
  rw [ht'] at hf
  change ((graphEdges T).card : ℤ) = (T.card : ℤ) - ((span T 0).card : ℤ) + (cross l u).card
  omega

private noncomputable def facePts (l u : Coords) : Finset Coords :=
  (Icc l (fun i => u i - 1)).filter (fun v => ht v = -1)

private theorem mem_facePts (l u : Coords) (v : Coords) :
    v ∈ facePts l u ↔ ht v = -1 ∧ ∀ i, l i ≤ v i ∧ v i < u i := by
  simp only [facePts, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hl,hu⟩,h⟩
    exact ⟨h,fun i => ⟨hl i,by have h := hu i; change v i ≤ u i - 1 at h; omega⟩⟩
  · rintro ⟨h,hb⟩
    exact ⟨⟨fun i => (hb i).1,fun i => by have h := (hb i).2; change v i ≤ u i - 1; omega⟩,h⟩

private theorem cross_card (l u : Coords) :
    (cross l u).card = (facePts l u).card + ((cross l u).image Prod.fst).card := by
  let X := cross l u
  let succ (p : ℤ × ℤ) := (p.1,p.2+1)
  let ends := X.filter (fun p => succ p ∉ X)
  have hends : ends.card = (X.image Prod.fst).card := by
    have h : ends.image Prod.fst = X.image Prod.fst := by
      apply subset_antisymm (image_subset_image (filter_subset _ _))
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      let U := (X.filter (fun q => q.1 = p.1)).image Prod.snd
      have hU : U.Nonempty := ⟨p.2,mem_image_of_mem _ (by simp [hp])⟩
      obtain ⟨q,hq,he⟩ := mem_image.mp (max'_mem U hU)
      have ⟨hqt,hqa⟩ := mem_filter.mp hq
      refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hqt,?_⟩,hqa⟩
      intro hn
      have hm : q.2+1 ∈ U :=
        mem_image.mpr ⟨succ q,mem_filter.mpr ⟨hn,hqa⟩,rfl⟩
      have hb : q.2+1 ≤ U.max' hU := le_max' U _ hm
      omega
    rw [← h]
    symm
    rw [card_image_iff]
    intro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    change a = c at he
    subst c
    obtain ⟨hp,hnp⟩ := mem_filter.mp hp
    obtain ⟨hq,hnq⟩ := mem_filter.mp hq
    change (a,b+1) ∉ cross l u at hnp
    change (a,d+1) ∉ cross l u at hnq
    rw [cross_iff] at hp hq hnp hnq
    exact congrArg (a, ·) (by dsimp at *; omega : b = d)
  have hf : (X.filter (fun p => succ p ∈ X)).card = (facePts l u).card := by
    apply Finset.card_bij (fun p _ => ![p.1,p.2,-1-p.1-p.2])
    · rintro ⟨a,b⟩ h
      simp only [X, mem_filter, succ, cross_iff] at h
      rw [mem_facePts]
      simp [ht,Fin.sum_univ_three,Fin.forall_fin_succ]
      omega
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro v hv
      refine ⟨(v 0,v 1), ?_, ?_⟩
      · simp only [X, mem_filter, succ, cross_iff]
        rw [mem_facePts] at hv
        have h₀ := hv.2 0
        have h₁ := hv.2 1
        have h₂ := hv.2 2
        have he := hv.1
        simp [ht,Fin.sum_univ_three] at he
        omega
      · funext i
        have he := hv
        rw [mem_facePts] at he
        have h₀ := he.1
        simp [ht,Fin.sum_univ_three] at h₀
        fin_cases i <;> simp <;> omega
  have he := card_filter_add_card_filter_not (s := X) (fun p => succ p ∈ X)
  change _ + ends.card = _ at he
  change X.card = (facePts l u).card + (X.image Prod.fst).card
  omega

private theorem cross_rows (l u : Coords) (h : (hull l u).Nonempty) :
    ((cross l u).image Prod.fst).card + 1 = (span (hull l u) 0).card := by
  let S := span (hull l u) 0
  have hS : S.Nonempty := h.image _
  let m := S.max' hS
  have hm : m ∈ S := max'_mem S hS
  have he : (cross l u).image Prod.fst = S.erase m := by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      let v := mkV p.1 p.2 0 (Or.inl rfl)
      have h0 : ht v.1 = 0 := ht_mkV ..
      have ⟨hv,hn⟩ := (hull_edge_zero l u v h0).mpr hp
      have hn' : (nb v 0).1 0 ∈ S := mem_image_of_mem _ hn
      have hle : (nb v 0).1 0 ≤ m := le_max' S _ hn'
      rw [nb_apply,if_pos rfl,h0] at hle
      change p.1 + (1 - 2 * 0) ≤ m at hle
      exact mem_erase.mpr ⟨by omega, mem_image_of_mem _ hv⟩
    · intro ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      have hle : a ≤ m := le_max' S a ha
      obtain ⟨v,hv,hva⟩ := mem_image.mp ha
      obtain ⟨w,hw,hwm⟩ := mem_image.mp hm
      let T := (hull l u).filter (fun v => v.1 0 ≤ a)
      have hT : T ⊂ hull l u := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
        intro he
        have hw' : w ∈ T := he ▸ hw
        have hwa := (mem_filter.mp hw').2
        omega
      obtain ⟨z,hz,i,hn,hnt⟩ := hull_cut l u hT ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩
      have hz' := (mem_filter.mp hz).1
      have hza := (mem_filter.mp hz).2
      have hn' : a < (nb z i).1 0 := by
        by_contra! hb
        exact hnt (mem_filter.mpr ⟨hn,hb⟩)
      rw [nb_apply] at hn'
      have hi : i = 0 := by split at hn' <;> omega
      subst i
      rw [if_pos rfl] at hn'
      have h0 : ht z.1 = 0 := by have := z.2; omega
      have he : z.1 0 = a := by omega
      exact mem_image.mpr ⟨(z.1 0,z.1 1),(hull_edge_zero l u z h0).mp ⟨hz',hn⟩,he⟩
  rw [he, card_erase_of_mem hm]
  change S.card - 1 + 1 = S.card
  have := card_pos.mpr hS
  omega

-- Contract each row to a vertex. The first edge between neighboring
-- rows joins them, and each additional edge counts one complete hexagon.
private theorem val_hull (l u : Coords) (h : (hull l u).Nonempty) :
    val (hull l u) - (hull l u).card = (facePts l u).card - (1 : ℤ) := by
  have h₁ := val_hull_components l u
  have h₂ := cross_card l u
  have h₃ := cross_rows l u h
  omega


private noncomputable def rect (a b : ℤ) : Finset (ℤ × ℤ) := Ico 0 a ×ˢ Ico 0 b

private theorem mem_rect {a b : ℤ} {x : ℤ × ℤ} :
    x ∈ rect a b ↔ 0 ≤ x.1 ∧ x.1 < a ∧ 0 ≤ x.2 ∧ x.2 < b := by
  simp [rect, and_assoc]

private theorem card_rect {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((rect a b).card : ℤ) = a*b := by
  simp [rect, Int.card_Ico, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]

private noncomputable def corner (r : ℤ) : Finset (ℤ × ℤ) :=
  (rect r r).filter fun p => p.1 + p.2 < r

private theorem card_corner (r : ℤ) (hr : 0 ≤ r) :
    2 * ((corner r).card : ℤ) = r*(r+1) := by
  let R := rect r r
  let L := corner r
  let U := R.filter (fun p => ¬p.1+p.2<r)
  let M := L.filter (fun p => p.1+p.2 = r-1)
  let D := L.filter (fun p => p.1+p.2 ≠ r-1)
  have h₁ : L.card + U.card = R.card := card_filter_add_card_filter_not _
  have h₂ : M.card + D.card = L.card := card_filter_add_card_filter_not _
  have h₃ : M.card = (Ico (0:ℤ) r).card := by
    apply card_bij (fun p _ => p.1)
    · rintro ⟨x,y⟩ hp
      simp [M,L,corner,mem_rect] at hp
      simp [hp.1.1.1, hp.1.1.2.1]
    · rintro ⟨x,y⟩ hp ⟨a,b⟩ hq h
      simp [M,L,corner] at hp hq
      exact Prod.ext h (by dsimp at *; omega)
    · intro x hx
      rw [mem_Ico] at hx
      refine ⟨(x,r-1-x), ?_, rfl⟩
      simp [M,L,corner,mem_rect]
      omega
  have h₄ : U.card = D.card := by
    apply card_bij (fun p _ => (r-1-p.1,r-1-p.2))
    · rintro ⟨x,y⟩ hp
      simp [U,R,mem_rect] at hp
      simp [D,L,corner,mem_rect]
      omega
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨x,y⟩ hp
      simp [D,L,corner,mem_rect] at hp
      exact ⟨(r-1-x,r-1-y), by simp [U,R,mem_rect]; omega, by simp⟩
  have hR : ((R.card : ℕ) : ℤ) = r*r := card_rect hr hr
  have hM : (M.card : ℤ) = r := by rw [h₃, Int.card_Ico, sub_zero, Int.toNat_of_nonneg hr]
  change 2 * (L.card : ℤ) = _
  linarith

private noncomputable def band (a b c z : ℤ) : Finset (ℤ × ℤ) :=
  (rect a b).filter (fun p => 0 ≤ z-p.1-p.2 ∧ z-p.1-p.2 < c)

private theorem band_cut (a b c z r s : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r ∧ r ≤ a ∧ r ≤ b)
    (hs : 0 ≤ s ∧ s ≤ a ∧ s ≤ b)
    (hrs : r+s ≤ a+b-1)
    (hl : r=0 ∨ r ≤ z-c+1) (hh : s=0 ∨ z < a+b-1-s) :
    (2 * (band a b c z).card : ℤ) ≤ 2*a*b-r*(r+1)-s*(s+1) := by
  let R := rect a b
  let L := R.filter (fun p => p.1+p.2 < r)
  let U := R.filter (fun p => a+b-2-p.1-p.2 < s)
  have hL : L = corner r := by
    ext p
    simp [L,R,corner,mem_rect]
    omega
  have hU : U.card = (corner s).card := by
    apply card_bij (fun p _ => (a-1-p.1,b-1-p.2))
    · intro p hp
      simp [U,R,mem_rect] at hp
      simp [corner,mem_rect]
      omega
    · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · intro p hp
      simp [corner,mem_rect] at hp
      exact ⟨(a-1-p.1,b-1-p.2),by simp [U,R,mem_rect]; omega,by simp⟩
  have hd : Disjoint L U := by
    rw [disjoint_left]
    intro p hp hq
    simp [L,U] at hp hq
    omega
  have hdu : Disjoint (L ∪ U) (band a b c z) := by
    rw [disjoint_left]
    intro p hp hq
    simp [L,U,R,band,mem_rect] at hp hq
    omega
  have hsub : (L ∪ U) ∪ band a b c z ⊆ R := by
    intro p hp
    simp [L,U,band,R] at hp ⊢
    aesop
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdu,card_union_of_disjoint hd,hL,hU] at hc
  have h₁ := card_corner r hr.1
  have h₂ := card_corner s hs.1
  have h₃ : (R.card : ℤ) = a*b := card_rect ha hb
  linarith

private theorem band_lower_cut (a b c z r s : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r ∧ r ≤ a ∧ r ≤ b)
    (hs : 0 ≤ s ∧ s ≤ a ∧ s ≤ b)
    (hl : z-c+1 ≤ r) (hh : a+b-2-s ≤ z) :
    2*a*b-r*(r+1)-s*(s+1) ≤ (2 * (band a b c z).card : ℤ) := by
  let L := corner r
  let U := (corner s).image (fun p => (a-1-p.1,b-1-p.2))
  have hsub : rect a b ⊆ (L ∪ U) ∪ band a b c z := by
    intro p hp
    have h := mem_rect.mp hp
    rw [mem_union,mem_union]
    by_cases hb' : p ∈ band a b c z
    · exact Or.inr hb'
    · left
      have hx : ¬(0 ≤ z-p.1-p.2 ∧ z-p.1-p.2<c) := by
        simpa [band,hp] using hb'
      by_cases he : p.1+p.2 < r
      · exact Or.inl (by simp [L,corner,mem_rect]; omega)
      · right
        refine mem_image.mpr ⟨(a-1-p.1,b-1-p.2), ?_, by simp⟩
        simp [corner,mem_rect]
        omega
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hU : U.card = (corner s).card :=
    card_image_of_injective _ (by
      rintro ⟨x,y⟩ ⟨v,w⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      omega)
  rw [hU] at hc
  have h₁ := card_corner r hr.1
  have h₂ := card_corner s hs.1
  have h₃ := card_rect ha hb
  change (rect a b).card ≤ (corner r).card + (corner s).card + _ at hc
  linarith

-- The section is a diagonal band in a rectangle. Removing the two
-- triangular corners gives a bound in terms of the sum of the widths.
private theorem band_upper (a b c z : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    12 * ((band a b c z).card : ℤ) ≤ (a+b+c)^2 + 3 := by
  have hsq : 0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 := by positivity
  by_cases hd : a+b-1 ≤ c
  · have h₁ := card_le_card (filter_subset (fun p : ℤ × ℤ => 0 ≤ z-p.1-p.2 ∧ z-p.1-p.2<c) (rect a b))
    have hb' : ((band a b c z).card : ℤ) ≤ a*b := by rw [← card_rect ha hb]; exact_mod_cast h₁
    by_cases he : a+b-c = 1
    · have heq : (a+b-c)^2 = 1 := by rw [he]; norm_num
      nlinarith
    · have h₃ : (2*(a+b))^2 ≤ (a+b+c)^2 := by
        exact (sq_le_sq₀ (by omega) (by omega)).mpr (by omega)
      nlinarith [sq_nonneg (a-b)]
  · let d := a+b-1-c
    let r := min d (max 0 (z-c+1))
    let s := d-r
    have hr : 0 ≤ r ∧ r ≤ a ∧ r ≤ b := by dsimp [r,d]; omega
    have hs : 0 ≤ s ∧ s ≤ a ∧ s ≤ b := by dsimp [s,r,d]; omega
    have h₁ := band_cut a b c z r s ha hb hr hs
      (by dsimp [s,d]; omega) (by dsimp [r,d]; omega) (by dsimp [s,r,d]; omega)
    have h₂ : r+s = a+b-1-c := by dsimp [s,d]; omega
    have he : (a+b+c)^2+3 - 6*(2*a*b-r*(r+1)-s*(s+1)) =
        2*((a-b)^2+(b-c)^2+(c-a)^2)+3*(r-s)^2 := by
      linarith only [show (r+s+1)^2 = (a+b-c)^2 by congr 1; omega]
    nlinarith [sq_nonneg (r-s)]

private theorem face_band (l u : Coords) (i : Fin 3) :
    (facePts l u).card =
      (band (u (i+1)-l (i+1)) (u (i+2)-l (i+2)) (u i-l i) (-1-ht l)).card := by
  apply card_bij (fun p _ => (p (i+1)-l (i+1),p (i+2)-l (i+2)))
  · intro p hp
    rw [mem_facePts] at hp
    have h₁ := hp.2 i
    have h₂ := hp.2 (i+1)
    have h₃ := hp.2 (i+2)
    have ha := triple_ht p i
    have hb := triple_ht l i
    simp [band,mem_rect]
    omega
  · intro v hv w hw he
    rw [mem_facePts] at hv hw
    have ha := triple_ht v i
    have hb := triple_ht w i
    simp only [Prod.mk.injEq] at he
    funext j
    have hj : j=i ∨ j=i+1 ∨ j=i+2 := by fin_cases j <;> fin_cases i <;> decide
    rcases hj with rfl | rfl | rfl <;> omega
  · rintro ⟨a,b⟩ h
    let p (j : Fin 3) := if j = i+1 then l (i+1)+a
      else if j = i+2 then l (i+2)+b else -1-l (i+1)-a-l (i+2)-b
    have hpi : p i = -1-l (i+1)-a-l (i+2)-b := by fin_cases i <;> simp [p]
    have hpj : p (i+1) = l (i+1)+a := by simp [p]
    have hpk : p (i+2) = l (i+2)+b := by fin_cases i <;> simp [p]
    have hb := triple_ht l i
    simp [band,mem_rect] at h
    refine ⟨p, (mem_facePts l u p).mpr ⟨?_,?_⟩, by simp [hpj,hpk]⟩
    · rw [triple_ht _ i, hpi,hpj,hpk]
      omega
    · intro j
      have hj : j=i ∨ j=i+1 ∨ j=i+2 := by fin_cases j <;> fin_cases i <;> decide
      rcases hj with rfl | rfl | rfl <;> omega


private def q (n : ℤ) : ℤ := ((n-3)^2+3)/12

private def target (n : ℤ) : ℤ := max 0 (2*n-3+3*q n)

private theorem q_mono {m n : ℤ} (hm : 1 ≤ m) (h : m ≤ n) : q m ≤ q n := by
  by_cases h3 : m ≤ 3
  · have he : q m = 0 := by interval_cases m <;> decide
    have hp : 0 ≤ q n := by unfold q; positivity
    omega
  · unfold q
    have he : (m-3)^2 ≤ (n-3)^2 := by exact (sq_le_sq₀ (by omega) (by omega)).mpr (by omega)
    omega

private theorem target_mono {m n : ℤ} (hm : 0 ≤ m) (h : m ≤ n) :
    target m ≤ target n := by
  by_cases h0 : m = 0
  · subst m
    have he : target 0 = 0 := by decide
    unfold target at *
    omega
  · have := q_mono (by omega : 1 ≤ m) h
    unfold target
    omega

private theorem q_split {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    q m + q n ≤ q (m+n) + 1 := by
  by_cases h3 : m ≤ 3
  · have h0 : q m = 0 := by interval_cases m <;> decide
    have := q_mono hn (show n ≤ m+n by omega)
    omega
  by_cases h3' : n ≤ 3
  · have h0 : q n = 0 := by interval_cases n <;> decide
    have := q_mono hm (show m ≤ m+n by omega)
    omega
  unfold q
  have h₁ : 0 ≤ (m-3)*(n-3) := mul_nonneg (by omega) (by omega)
  have h₂ : (m-3)^2+(n-3)^2 ≤ (m+n-3)^2 := by nlinarith
  omega

private theorem boundary_pos {T : Finset V} (he : T.Nonempty) :
    0 < (boundary T).card := by
  have hu : 0 < (span T 0).card := card_pos.mpr (he.image _)
  have hh := ends_ge T 0
  have hs : rowEnds T 0 ⊆ boundary T := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,_,hn⟩
  exact hu.trans_le (hh.trans (card_le_card hs))

private theorem defect_bound (T : Finset V) (m : ℕ)
    (h : ∀ v ∈ T, 3 - deg T v ≤ m) :
    defect T ≤ (m : ℤ)*(boundary T).card := by
  rw [defect_sum]
  calc
    _ ≤ ∑ v ∈ T, if deg T v < 3 then (m : ℤ) else 0 := by
      apply sum_le_sum
      intro v hv
      have h₁ := h v hv
      have h₂ := deg_le T v
      split <;> omega
    _ = _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have he : T.filter (fun v => deg T v < 3) = boundary T := by
        ext v
        exact mem_filter.trans mem_boundary.symm
      rw [he, mul_comm]

private theorem split_graph {T : Finset V} (P : V → Prop) [DecidablePred P]
    (h : ∀ v ∈ T, ∀ i, nb v i ∈ T → (P v ↔ P (nb v i))) :
    let L := T.filter P
    let U := T.filter (fun v => ¬ P v)
    T.card = L.card + U.card ∧
    val T = val L + val U ∧
    (boundary T).card = (boundary L).card + (boundary U).card := by
  dsimp
  refine ⟨(card_filter_add_card_filter_not P).symm, ?_, ?_⟩
  · have h₁ : graphEdges (T.filter P) = (graphEdges T).filter (fun p => P p.1) := by
      ext ⟨v,i⟩
      simp only [graphEdges,mem_filter,mem_product,mem_univ,and_true]
      constructor
      · aesop
      · rintro ⟨⟨hv,h0,hn⟩,hp⟩
        exact ⟨⟨hv,hp⟩,h0,hn,(h v hv i hn).mp hp⟩
    have h₂ : graphEdges (T.filter (fun v => ¬ P v)) =
        (graphEdges T).filter (fun p => ¬ P p.1) := by
      ext ⟨v,i⟩
      simp only [graphEdges,mem_filter,mem_product,mem_univ,and_true]
      constructor
      · aesop
      · rintro ⟨⟨hv,h0,hn⟩,hp⟩
        exact ⟨⟨hv,hp⟩,h0,hn,fun hp' => hp ((h v hv i hn).mpr hp')⟩
    have he := card_filter_add_card_filter_not (s := graphEdges T) (fun p => P p.1)
    unfold val
    rw [h₁,h₂]
    omega
  · have h₁ : boundary (T.filter P) = (boundary T).filter P := by
      ext v
      simp only [boundary,mem_filter]
      constructor
      · rintro ⟨⟨hv,hp⟩,i,hi⟩
        exact ⟨⟨hv,i,fun hn => hi ⟨hn,(h v hv i hn).mp hp⟩⟩,hp⟩
      · rintro ⟨⟨hv,i,hi⟩,hp⟩
        exact ⟨⟨hv,hp⟩,i,fun hn => hi hn.1⟩
    have h₂ : boundary (T.filter (fun v => ¬ P v)) =
        (boundary T).filter (fun v => ¬ P v) := by
      ext v
      simp only [boundary,mem_filter]
      constructor
      · rintro ⟨⟨hv,hp⟩,i,hi⟩
        exact ⟨⟨hv,i,fun hn => hi ⟨hn,fun hp' => hp ((h v hv i hn).mpr hp')⟩⟩,hp⟩
      · rintro ⟨⟨hv,i,hi⟩,hp⟩
        exact ⟨⟨hv,hp⟩,i,fun hn => hi hn.1⟩
    rw [h₁,h₂]
    exact (card_filter_add_card_filter_not P).symm

-- Erasing a vertex of degree at most one cannot increase the boundary.
-- A missing coordinate slice splits the remaining graph. With all slices
-- present, the three widths are bounded by the number of boundary vertices.
private theorem val_sub_card_bound (T : Finset V) (hne : T.Nonempty) :
    val T - T.card + 1 ≤ q (boundary T).card := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    have hp := boundary_pos hne
    have hq : 0 ≤ q (boundary T).card := by unfold q; positivity
    by_cases hz : T.card ≤ 1
    · obtain ⟨v,hv⟩ := hne
      have hsing : T = {v} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
        simpa using hz
      have he : val ({v} : Finset V) = 0 := by simp [val,graphEdges,nb_ne]
      rw [hsing] at hq ⊢
      rw [he,card_singleton]
      omega
    by_cases hd : ∃ v ∈ T, deg T v ≤ 1
    · obtain ⟨v,hv,hd⟩ := hd
      have hs := erase_ssubset hv
      have hc := card_erase_of_mem hv
      have hne' : (T.erase v).Nonempty := card_pos.mp (by omega)
      have hh := ih _ hs hne'
      have he := val_erase hv
      have hmono := q_mono (n := (boundary T).card) (by have := boundary_pos hne'; omega :
          1 ≤ ((boundary (T.erase v)).card : ℤ)) (by exact_mod_cast boundary_erase hv hd)
      omega
    push Not at hd
    let l (i : Fin 3) := (span T i).min' (hne.image _)
    let u (i : Fin 3) := (span T i).max' (hne.image _)
    have hsub (i : Fin 3) : span T i ⊆ Icc (l i) (u i) := by
      intro a ha
      exact mem_Icc.mpr ⟨min'_le _ _ ha,le_max' _ _ ha⟩
    by_cases hgap : ∃ i, span T i ≠ Icc (l i) (u i)
    · obtain ⟨i,hi⟩ := hgap
      obtain ⟨a,ha,han⟩ := exists_of_ssubset (lt_of_le_of_ne (hsub i) hi)
      have ha' := mem_Icc.mp ha
      have hlo : l i ∈ span T i := min'_mem _ _
      have hhi : u i ∈ span T i := max'_mem _ _
      have h₀ : a ≠ l i := fun h => han (h ▸ hlo)
      have h₁ : a ≠ u i := fun h => han (h ▸ hhi)
      let P (v : V) := v.1 i < a
      let L := T.filter P
      let U := T.filter (fun v => ¬P v)
      have hL : L.Nonempty := by
        obtain ⟨v,hv,he⟩ := mem_image.mp hlo
        exact ⟨v,mem_filter.mpr ⟨hv,by dsimp [P]; omega⟩⟩
      have hU : U.Nonempty := by
        obtain ⟨v,hv,he⟩ := mem_image.mp hhi
        exact ⟨v,mem_filter.mpr ⟨hv,by dsimp [P]; omega⟩⟩
      have hsplit := split_graph (T := T) P (by
        intro v hv j hn
        have h₁ : v.1 i ≠ a := fun he => han (he ▸ mem_image_of_mem _ hv)
        have h₂ : (nb v j).1 i ≠ a := fun he => han (he ▸ mem_image_of_mem _ hn)
        have h₃ := v.2
        dsimp [P]
        rw [nb_apply] at h₂ ⊢
        split <;> omega)
      change T.card = L.card + U.card ∧ val T = val L + val U ∧
        (boundary T).card = (boundary L).card + (boundary U).card at hsplit
      have hlsub : L ⊂ T := by
        refine lt_of_le_of_ne (filter_subset _ _) (fun he => ?_)
        have hh := card_pos.mpr hU
        rw [he] at hsplit
        omega
      have husub : U ⊂ T := by
        refine lt_of_le_of_ne (filter_subset _ _) (fun he => ?_)
        have hh := card_pos.mpr hL
        rw [he] at hsplit
        omega
      have hlb := ih _ hlsub hL
      have hub := ih _ husub hU
      have hs := q_split (m := (boundary L).card) (n := (boundary U).card)
        (by have := boundary_pos hL; omega) (by have := boundary_pos hU; omega)
      have hcard : ((boundary T).card : ℤ) = (boundary L).card + (boundary U).card := by
        exact_mod_cast hsplit.2.2
      rw [← hcard] at hs
      omega
    push Not at hgap
    have hT : T ⊆ hull l u := by
      intro v hv
      exact (mem_hull l u v).mpr (fun i => mem_Icc.mp (hsub i (mem_image_of_mem _ hv)))
    have hH : (hull l u).Nonempty := hne.mono hT
    have hwidth (i : Fin 3) : 0 ≤ u i - l i := by
      have hh : l i ≤ u i := le_max' _ _ (min'_mem _ _)
      omega
    have hsum : (∑ i, (u i-l i)) + 3 ≤ (boundary T).card := by
      have hh := defect_bound T 1 (by intro v hv; have := hd v hv; omega)
      have hs : (∑ i, ((span T i).card : ℤ)) ≤ defect T := by
        rw [defect_ends]
        exact sum_le_sum (fun i _ => by exact_mod_cast ends_ge T i)
      have he (i : Fin 3) : ((span T i).card : ℤ) = u i-l i+1 := by
        rw [hgap,Int.card_Icc,Int.toNat_of_nonneg]
        · ring
        · have := hwidth i
          omega
      simp_rw [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
      omega
    let W := u-l
    let i := ((univ : Finset (Fin 3)).image W).max' (by simp)
    obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ univ.image W from max'_mem _ _)
    have hm (k : Fin 3) : u k-l k ≤ u j-l j := by
      have hh : W k ≤ i := le_max' _ _ (mem_image_of_mem _ (mem_univ k))
      rwa [← hj] at hh
    have hb := band_upper _ _ _ (-1-ht l) (hwidth (j+1)) (hwidth (j+2)) (hm _) (hm _)
    rw [← face_band] at hb
    have he : (u (j+1)-l (j+1))+(u (j+2)-l (j+2))+(u j-l j) = ∑ i, (u i-l i) := by
      have he := triple_ht (u-l) j
      exact (by
        change (u-l) (j+1)+(u-l) (j+2)+(u-l) j = ht (u-l)
        omega)
    rw [he] at hb
    have hsum₀ : 0 ≤ ∑ i, (u i-l i) := sum_nonneg (fun i _ => hwidth i)
    have hsq : (∑ i, (u i-l i))^2 ≤ (((boundary T).card : ℤ)-3)^2 := by
      exact (sq_le_sq₀ (by omega) (by omega)).mpr (by omega)
    have hval := val_sub_card_le_hull l u hT hne
    rw [val_hull l u hH] at hval
    unfold q
    omega

private theorem val_bound (T : Finset V) : val T ≤ target (boundary T).card := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases hne : T.Nonempty
    · by_cases h0 : ∃ v ∈ T, deg T v = 0
      · obtain ⟨v,hv,h0⟩ := h0
        have he := val_erase hv
        have hb := boundary_erase hv (by omega)
        have hh := ih _ (erase_ssubset hv)
        have hm := target_mono (n := (boundary T).card) (by positivity : 0 ≤ ((boundary (T.erase v)).card : ℤ))
          (by exact_mod_cast hb)
        omega
      · push Not at h0
        have hh := val_sub_card_bound T hne
        have hd := defect_bound T 2 (by intro v hv; have := h0 v hv; omega)
        unfold target defect at *
        omega
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp [val,graphEdges,target,q]


private theorem span_full (l u : Coords) (z : ℤ)
    (hz : ht l = -1-z) (hw : ∀ i, 0 ≤ u i-l i)
    (htop : ∀ i, u i-l i ≤ z+2)
    (hbot : ∀ i, z+1 ≤ (u (i+1)-l (i+1))+(u (i+2)-l (i+2))) (i : Fin 3) :
    span (hull l u) i = Icc (l i) (u i) := by
  apply subset_antisymm
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ((mem_hull l u w).mp hw i)
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv
    let x := v-l i
    let y := min (u (i+1)-l (i+1)) (max 0 (z+1-x))
    let k := max 0 (z+1-x)-y
    have hx : 0 ≤ x ∧ x ≤ u i-l i := by dsimp [x]; omega
    have hy : 0 ≤ y ∧ y ≤ u (i+1)-l (i+1) := by
      have := hw (i+1)
      dsimp [y]
      omega
    have hk : 0 ≤ k ∧ k ≤ u (i+2)-l (i+2) := by
      have := hw (i+2)
      have := hbot i
      dsimp [k,y]
      omega
    have hsum : x+y+k = max x (z+1) := by dsimp [k]; omega
    let p (j : Fin 3) := l j + if j=i then x else if j=i+1 then y else k
    have pi : p i = l i+x := by simp [p]
    have pj : p (i+1) = l (i+1)+y := by fin_cases i <;> simp [p]
    have pk : p (i+2) = l (i+2)+k := by fin_cases i <;> simp [p]
    have hp : ht p = 0 ∨ ht p = 1 := by
      have he := triple_ht l i
      have hb := htop i
      rw [triple_ht p i,pi,pj,pk]
      omega
    refine mem_image.mpr ⟨⟨p,hp⟩,(mem_hull l u _).mpr ?_,by change p i = v; rw [pi]; dsimp [x]; omega⟩
    intro j
    have hj : j=i ∨ j=i+1 ∨ j=i+2 := by fin_cases j <;> fin_cases i <;> decide
    change l j ≤ p j ∧ p j ≤ u j
    rcases hj with rfl | rfl | rfl <;> omega

private theorem band_balanced (t : ℤ) (ht0 : 0 ≤ t) :
    let a := t/3
    let b := (t+1)/3
    let c := (t+2)/3
    let z := (t-3)/2
    (t^2+3)/12 ≤ (band a b c z).card := by
  dsimp only
  by_cases hsmall : t < 5
  · interval_cases t
    · norm_num
    · norm_num
    · norm_num
    · norm_num
      exact ⟨(0,0),by norm_num [band,mem_rect]⟩
    · norm_num
      exact ⟨(0,0),by norm_num [band,mem_rect]⟩
  let a := t/3
  let b := (t+1)/3
  let c := (t+2)/3
  let z := (t-3)/2
  let r := z-c+1
  let s := a+b-2-z
  have hsum : a+b+c = t := by dsimp [a,b,c]; omega
  have hab : 0 ≤ a ∧ 0 ≤ b ∧ a ≤ b ∧ b ≤ c ∧ c ≤ a+1 := by dsimp [a,b,c]; omega
  have hr : 0 ≤ r ∧ r ≤ a ∧ r ≤ b := by dsimp [r,z,a,b,c]; omega
  have hs : 0 ≤ s ∧ s ≤ a ∧ s ≤ b := by dsimp [s,z,a,b]; omega
  have hbal : r-s = 0 ∨ r-s = -1 := by dsimp [r,s,z]; omega
  have hsides : (a-b)^2+(b-c)^2+(c-a)^2 ≤ 2 := by
    have he₁ : a = b ∨ b = a+1 := by omega
    have he₂ : b = c ∨ c = b+1 := by omega
    have he₃ : c = a ∨ c = a+1 := by omega
    rcases he₁ with h₁|h₁ <;> rcases he₂ with h₂|h₂ <;> rcases he₃ with h₃|h₃ <;> nlinarith
  have hcorner : (r-s)^2 ≤ 1 := by rcases hbal with h|h <;> norm_num [h]
  have h₁ := band_lower_cut a b c z r s hab.1 hab.2.1 hr hs (by rfl) (by dsimp [s]; omega)
  have h₂ : r+s = a+b-1-c := by dsimp [r,s]; omega
  have he : (a+b+c)^2+3 - 6*(2*a*b-r*(r+1)-s*(s+1)) =
      2*((a-b)^2+(b-c)^2+(c-a)^2)+3*(r-s)^2 := by
    linarith only [show (r+s+1)^2 = (a+b-c)^2 by congr 1; omega]
  change (t^2+3)/12 ≤ (band a b c z).card
  rw [hsum] at he
  have hle : t^2+3 ≤ 12*(band a b c z).card+7 := by linarith
  omega

-- Balance the widths and center the band to maximize the face count.
private theorem hull_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ T : Finset V, defect T = n ∧ target n ≤ val T + defect T := by
  let t : ℤ := n-3
  let a := t/3
  let b := (t+1)/3
  let c := (t+2)/3
  let z := (t-3)/2
  let l : Coords := ![-1-z,0,0]
  let u : Coords := ![-1-z+a,b,c]
  have hz : ht l = -1-z := by simp [l,ht,Fin.sum_univ_three]
  have h₀ : u 0 - l 0 = a := by simp [u,l]
  have h₁ : u 1 - l 1 = b := by simp [u,l]
  have h₂ : u 2 - l 2 = c := by simp [u,l]
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have hu (i : Fin 3) : 0 ≤ u i-l i := by
    fin_cases i
    · change 0 ≤ u 0-l 0; rw [h₀]; dsimp [a]; omega
    · change 0 ≤ u 1-l 1; rw [h₁]; dsimp [b]; omega
    · change 0 ≤ u 2-l 2; rw [h₂]; dsimp [c]; omega
  have htop (i : Fin 3) : u i-l i ≤ z+2 := by
    fin_cases i
    · change u 0-l 0 ≤ z+2; rw [h₀]; dsimp [a,z]; omega
    · change u 1-l 1 ≤ z+2; rw [h₁]; dsimp [b,z]; omega
    · change u 2-l 2 ≤ z+2; rw [h₂]; dsimp [c,z]; omega
  have hbot (i : Fin 3) : z+1 ≤ (u (i+1)-l (i+1))+(u (i+2)-l (i+2)) := by
    fin_cases i
    · change z+1 ≤ (u 1-l 1)+(u 2-l 2); rw [h₁,h₂]; dsimp [b,c,z]; omega
    · change z+1 ≤ (u 2-l 2)+(u 0-l 0); rw [h₂,h₀]; dsimp [c,a,z]; omega
    · change z+1 ≤ (u 0-l 0)+(u 1-l 1); rw [h₀,h₁]; dsimp [a,b,z]; omega
  have he (i : Fin 3) := span_full l u z hz hu htop hbot i
  have hne : (hull l u).Nonempty := by
    have h : l 0 ∈ span (hull l u) 0 := by rw [he]; exact mem_Icc.mpr ⟨le_rfl,by have := hu 0; omega⟩
    obtain ⟨v,hv,_⟩ := mem_image.mp h
    exact ⟨v,hv⟩
  have hcard (i : Fin 3) : ((span (hull l u) i).card : ℤ) = u i-l i+1 := by
    rw [he, Int.card_Icc, Int.toNat_of_nonneg]
    · ring
    · have := hu i
      omega
  have hd : defect (hull l u) = n := by
    rw [defect_hull]
    simp only [hcard,Fin.sum_univ_three,h₀,h₁,h₂]
    dsimp [a,b,c,t]
    omega
  have hf := band_balanced t ht0
  change (t^2+3)/12 ≤ (band a b c z).card at hf
  have hg := face_band l u 2
  change (facePts l u).card = (band (u 0-l 0) (u 1-l 1) (u 2-l 2) (-1-ht l)).card at hg
  rw [h₀,h₁,h₂,hz,show -1-(-1-z)=z by ring] at hg
  rw [← hg] at hf
  have hval := val_hull l u hne
  have hval' : 0 ≤ val (hull l u) := by unfold val; positivity
  refine ⟨hull l u,hd,?_⟩
  have hdef := hd
  unfold defect at hdef
  unfold target q
  change max 0 (2*(n:ℤ)-3+3*((t^2+3)/12)) ≤ _
  omega


private noncomputable def filled (S : Finset Brick) : Finset V :=
  (enclosed_finite S).toFinset.image equiv

private theorem mem_filled (S : Finset Brick) (v : V) :
    v ∈ filled S ↔ Enclosed S (equiv.symm v) := by
  simp only [filled,mem_image,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa
  · intro h
    exact ⟨equiv.symm v,h,equiv.apply_symm_apply v⟩

private theorem filled_boundary (S : Finset Brick) :
    boundary (filled S) ⊆ S.image equiv := by
  intro v hv
  obtain ⟨hv,i,hi⟩ := mem_filter.mp hv
  have hc : equiv.symm v ∈ S := by
    rcases (mem_filled _ _).mp hv with hs | hf
    · exact hs
    · by_contra hs
      apply hi
      rw [mem_filled]
      by_cases hn : equiv.symm (nb v i) ∈ S
      · exact Or.inl hn
      right
      refine hf.subset ?_
      intro w hw
      have he : Adj (equiv.symm v) (equiv.symm (nb v i)) :=
        (adj_iff _ _).mpr ⟨i,by simp⟩
      exact (show Relation.ReflTransGen (fun x y => Adj x y ∧ y ∉ S)
        (equiv.symm (nb v i)) w from hw).head ⟨he,hn⟩
  exact mem_image.mpr ⟨equiv.symm v,hc,equiv.apply_symm_apply v⟩

private theorem blocked_eq (S : Finset Brick) : (blockedCount S : ℤ) = val (filled S) := by
  let T := filled S
  let f (p : V × Fin 3) := (equiv.symm p.1,equiv.symm (nb p.1 p.2))
  have hset : blockedOrdered S = ↑((incidences T).image f) := by
    ext ⟨u,v⟩
    change (Adj u v ∧ Enclosed S u ∧ Enclosed S v) ↔ (u,v) ∈ (incidences T).image f
    constructor
    · rintro ⟨hadj,hu,hv⟩
      obtain ⟨i,hi⟩ := (adj_iff _ _).mp hadj
      refine mem_image.mpr ⟨(equiv u,i), ?_,?_⟩
      · have hu' : equiv u ∈ T := (mem_filled _ _).mpr (by simpa)
        have hv' : equiv v ∈ T := (mem_filled _ _).mpr (by simpa)
        simp [incidences,hu',← hi,hv']
      · simp [f,← hi]
    · intro h
      obtain ⟨⟨w,i⟩,hm,he⟩ := mem_image.mp h
      have hw : w ∈ T ∧ nb w i ∈ T := by simpa [incidences] using hm
      cases he
      exact ⟨(adj_iff _ _).mpr ⟨i,by simp⟩,
        (mem_filled _ _).mp hw.1,(mem_filled _ _).mp hw.2⟩
  have hf : Function.Injective f := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have h₁ := equiv.symm.injective (congrArg Prod.fst h)
    change v = w at h₁
    subst w
    exact Prod.ext rfl (nb_inj _ (equiv.symm.injective (congrArg Prod.snd h)))
  unfold blockedCount val
  rw [hset,Set.ncard_coe_finset,card_image_of_injective _ hf,incidences_card]
  change (((2 * (graphEdges T).card) / 2 : ℕ) : ℤ) = ((graphEdges T).card : ℤ)
  omega

private def outside (T : Finset V) : Finset (V × Fin 3) :=
  (T ×ˢ univ).filter fun p => nb p.1 p.2 ∉ T

private theorem place_cones (T : Finset V) (n : ℕ) (h : defect T ≤ n) :
    ∃ S : Finset Brick, S.card = n ∧ val T + defect T ≤ blockedCount S := by
  let e (p : V × Fin 3) := equiv.symm (nb p.1 p.2)
  let R := (outside T).image e
  have hd : defect T = (outside T).card := defect_eq T
  have hc : R.card ≤ n := card_image_le.trans (by omega)
  obtain ⟨S,hRS,hcard⟩ := Infinite.exists_superset_card_eq R n hc
  have hb : T ⊆ filled S := by
    intro v hv
    rw [mem_filled]
    right
    refine ((T.image equiv.symm).finite_toSet).subset ?_
    intro w hw
    change Relation.ReflTransGen (fun x y => Adj x y ∧ y ∉ S) (equiv.symm v) w at hw
    have hh : equiv w ∈ T := by
      induction hw with
      | refl => simpa
      | @tail a b _ hab ih =>
        obtain ⟨i,hi⟩ := (adj_iff _ _).mp hab.1
        by_contra hn
        have hm : (equiv a,i) ∈ outside T := by simp [outside,ih,← hi,hn]
        have hR : b ∈ R := by
          refine mem_image.mpr ⟨(equiv a,i),hm,?_⟩
          simp [e,← hi]
        exact hab.2 (hRS hR)
    exact mem_image.mpr ⟨equiv w,hh,equiv.symm_apply_apply w⟩
  let F := (outside T).image (fun p => edgeAt p.1 p.2)
  have hsub : graphEdges T ∪ F ⊆ graphEdges (filled S) := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · have hh : p.1 ∈ T ∧ ht p.1.1 = 0 ∧ nb p.1 p.2 ∈ T := by
        simpa [graphEdges] using hp
      simp [graphEdges,hb hh.1,hh.2.1,hb hh.2.2]
    · obtain ⟨⟨v,i⟩,hv,rfl⟩ := mem_image.mp hp
      have ht : v ∈ T := by
        simpa [outside] using (mem_product.mp (mem_filter.mp hv).1).1
      refine (edgeAt_mem _ _).mpr ⟨hb ht,(mem_filled _ _).mpr (Or.inl (hRS ?_))⟩
      exact mem_image_of_mem e hv
  have hdis : Disjoint (graphEdges T) F := by
    rw [disjoint_left]
    intro p hp hF
    obtain ⟨⟨v,i⟩,hv,rfl⟩ := mem_image.mp hF
    exact (mem_filter.mp hv).2 ((edgeAt_mem _ _).mp hp).2
  have hf : F.card = (outside T).card := by
    apply card_image_iff.mpr
    rintro ⟨v,i⟩ hv ⟨w,j⟩ hw he
    have hh := congrArg Prod.snd he
    change i = j at hh
    subst j
    have he' := congrArg Prod.fst he
    have hv' : v ∈ T ∧ nb v i ∉ T := by simpa [outside] using hv
    have hw' : w ∈ T ∧ nb w i ∉ T := by simpa [outside] using hw
    by_cases h0 : ht v.1 = 0 <;> by_cases h1 : ht w.1 = 0
    all_goals simp [edgeAt,h0,h1] at he'
    · rw [he']
    · exact (hw'.2 (he' ▸ hv'.1)).elim
    · exact (hv'.2 (he'.symm ▸ hw'.1)).elim
    · have he'' := congrArg (fun v => nb v i) he'
      rw [nb_nb,nb_nb] at he''
      rw [he'']
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis,hf] at hh
  refine ⟨S,hcard,?_⟩
  rw [blocked_eq, hd]
  unfold val
  omega

private theorem blocked_bound (S : Finset Brick) : (blockedCount S : ℤ) ≤ target S.card := by
  rw [blocked_eq]
  exact (val_bound _).trans (target_mono (by positivity)
    (by exact_mod_cast (card_le_card (filled_boundary S)).trans (card_image_le)))

private theorem a_bound (n : ℕ) : (a n : ℤ) ≤ target n := by
  let M := target n
  have hM : 0 ≤ M := le_max_left _ _
  have hn : (a n) ≤ M.toNat := by
    unfold a
    refine csSup_le ?_ ?_
    · obtain ⟨S,hS⟩ := (Finset.exists_card_eq n : ∃ S : Finset Brick, S.card = n)
      exact ⟨blockedCount S,S,hS,rfl⟩
    · rintro k ⟨S,hS,rfl⟩
      have hh := blocked_bound S
      rw [hS] at hh
      omega
  omega

private theorem le_a {n : ℕ} {S : Finset Brick} (hS : S.card = n) :
    (blockedCount S : ℤ) ≤ a n := by
  have hb : BddAbove {k | ∃ T : Finset Brick, T.card = n ∧ blockedCount T = k} := by
    refine ⟨(target n).toNat,?_⟩
    rintro k ⟨T,hT,rfl⟩
    have hh := blocked_bound T
    rw [hT] at hh
    omega
  have h : blockedCount S ≤ a n := le_csSup hb ⟨S,hS,rfl⟩
  exact_mod_cast h

private theorem a_lower (n : ℕ) : target n ≤ (a n : ℤ) := by
  by_cases hn : 3 ≤ n
  · obtain ⟨T,hd,ht⟩ := hull_witness n hn
    obtain ⟨S,hS,hv⟩ := place_cones T n (by omega)
    exact ht.trans (hv.trans (le_a hS))
  interval_cases n
  · change 0 ≤ (a 0 : ℤ)
    positivity
  · change 0 ≤ (a 1 : ℤ)
    positivity
  · let S : Finset Brick := {(0,0),(1,0)}
    have hS : S.card = 2 := by
      simp [S]
    have hadj : Adj (0,0) (1,0) := by simp [Adj]
    obtain ⟨i,hi⟩ := (adj_iff (0,0) (1,0)).mp hadj
    have h₁ : equiv (0,0) ∈ filled S := (mem_filled _ _).mpr (by simp [Enclosed,S])
    have h₂ : equiv (1,0) ∈ filled S := (mem_filled _ _).mpr (by simp [Enclosed,S])
    have hh : edgeAt (equiv (0,0)) i ∈ graphEdges (filled S) :=
      (edgeAt_mem _ _).mpr ⟨h₁,hi ▸ h₂⟩
    have hpos : 0 < (graphEdges (filled S)).card := card_pos.mpr ⟨_,hh⟩
    have hle := le_a hS
    rw [blocked_eq] at hle
    unfold val at hle
    change 1 ≤ (a 2 : ℤ)
    omega

theorem prove (n : ℕ) :
    (a n : ℤ) = max 0 (2*(n:ℤ)-3+3*((((n:ℤ)-3)^2+3)/12)) :=
  le_antisymm (a_bound n) (a_lower n)

end Proof_S_oeis_a389539

theorem OMA.solution : type_of% @OMA.S_oeis_a389539.main := by
  exact Proof_S_oeis_a389539.prove
