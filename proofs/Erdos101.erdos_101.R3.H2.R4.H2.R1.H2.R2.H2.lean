import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R4.H2.R1.H2.R2.H2: a 16-coloring as two 4-colorings. First the
-- 4-coloring lemma: a pair (A, B) of subsets of G colors x by (x in A, x in B), giving four disjoint
-- classes inside G; for a member L of J, the condition W L i inside class i for all i says that A and
-- B have prescribed traces on a set of at most 16 points, so it holds for at least 4 ^ |G| / 4 ^ 16
-- pairs, and averaging keeps |J| / 4 ^ 16 members. Now enumerate each E i as e i 0, ..., e i 3; the
-- rows {a (e i r) j : j} and the columns {a (e i r) j : r} are four disjoint sets of at most 4 anchors
-- each, by injectivity of the labels. Applying the lemma to the rows and then to the columns of the
-- surviving members gives classes V1, V2 and T with |A| <= 4 ^ 16 4 ^ 16 |T| = 16 ^ 16 |T|, and
-- coloring b by (its V1 class, its V2 class) gives c (a (e i r) j) = (r, j) for every i in T.

namespace OMAStepE101Color16

open Finset

variable {α ι : Type*} [DecidableEq α]

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

/-- The color of `x` given by the pair `(A, B)`. -/
def color (A B : Finset α) (x : α) : Fin 4 :=
  if x ∈ A then (if x ∈ B then 3 else 2) else (if x ∈ B then 1 else 0)

theorem color_eq_iff (A B : Finset α) (x : α) (i : Fin 4) :
    color A B x = i ↔ ((x ∈ A ↔ (i = 2 ∨ i = 3)) ∧ (x ∈ B ↔ (i = 1 ∨ i = 3))) := by
  unfold color
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> fin_cases i <;> simp [hA, hB]

theorem mem_W_iff (W : Fin 4 → Finset α) (hW : Pairwise (fun i j => Disjoint (W i) (W j)))
    {x : α} {i : Fin 4} (hx : x ∈ W i) (j : Fin 4) : x ∈ W j ↔ i = j := by
  constructor
  · intro hj
    by_contra hne
    exact disjoint_left.mp (hW hne) hx hj
  · rintro rfl
    exact hx

theorem mem_X_iff (W : Fin 4 → Finset α) (x : α) :
    x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 ↔ ∃ i, x ∈ W i := by
  simp only [mem_union]
  constructor
  · rintro (((h | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i <;> simp_all

theorem good_iff (G A B : Finset α) (W : Fin 4 → Finset α)
    (hW : Pairwise (fun i j => Disjoint (W i) (W j))) (hWG : ∀ i, W i ⊆ G) :
    (∀ i, W i ⊆ G.filter (fun x => color A B x = i)) ↔
      (A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 2 ∪ W 3 ∧ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 1 ∪ W 3) := by
  constructor
  · intro h
    have hc : ∀ i, ∀ x ∈ W i, color A B x = i := fun i x hx => (mem_filter.mp (h i hx)).2
    constructor
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxA, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).1.mp hxA with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx2 | hx3)
        · exact ⟨((color_eq_iff A B x 2).mp (hc 2 x hx2)).1.mpr (Or.inl rfl), 2, hx2⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).1.mpr (Or.inr rfl), 3, hx3⟩
    · ext x
      rw [mem_inter, mem_X_iff, mem_union]
      constructor
      · rintro ⟨hxB, j, hxj⟩
        rcases ((color_eq_iff A B x j).mp (hc j x hxj)).2.mp hxB with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (hx1 | hx3)
        · exact ⟨((color_eq_iff A B x 1).mp (hc 1 x hx1)).2.mpr (Or.inl rfl), 1, hx1⟩
        · exact ⟨((color_eq_iff A B x 3).mp (hc 3 x hx3)).2.mpr (Or.inr rfl), 3, hx3⟩
  · rintro ⟨hA, hB⟩ i x hx
    have hxX : x ∈ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := (mem_X_iff W x).mpr ⟨i, hx⟩
    refine mem_filter.mpr ⟨hWG i hx, (color_eq_iff A B x i).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · intro hxA
      have hmem : x ∈ W 2 ∪ W 3 := by
        rw [← hA]
        exact mem_inter.mpr ⟨hxA, hxX⟩
      rcases mem_union.mp hmem with h2 | h3
      · exact Or.inl ((mem_W_iff W hW hx 2).mp h2)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hA]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1
    · intro hxB
      have hmem : x ∈ W 1 ∪ W 3 := by
        rw [← hB]
        exact mem_inter.mpr ⟨hxB, hxX⟩
      rcases mem_union.mp hmem with h1 | h3
      · exact Or.inl ((mem_W_iff W hW hx 1).mp h1)
      · exact Or.inr ((mem_W_iff W hW hx 3).mp h3)
    · rintro (rfl | rfl)
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_left _ hx
        exact (mem_inter.mp hmem).1
      · have hmem : x ∈ B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) := by
          rw [hB]
          exact mem_union_right _ hx
        exact (mem_inter.mp hmem).1

theorem count_good (G : Finset α) (W : Fin 4 → Finset α)
    (hW : Pairwise (fun i j => Disjoint (W i) (W j))) (hWG : ∀ i, W i ⊆ G ∧ (W i).card ≤ 4) :
    2 ^ G.card * 2 ^ G.card ≤ 4 ^ 16 * ((G.powerset ×ˢ G.powerset).filter (fun AB =>
      ∀ i, W i ⊆ G.filter (fun x => color AB.1 AB.2 x = i))).card := by
  have hXG : W 0 ∪ W 1 ∪ W 2 ∪ W 3 ⊆ G :=
    union_subset (union_subset (union_subset (hWG 0).1 (hWG 1).1) (hWG 2).1) (hWG 3).1
  have hX16 : (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card ≤ 16 := by
    have h0 := (hWG 0).2
    have h1 := (hWG 1).2
    have h2 := (hWG 2).2
    have h3 := (hWG 3).2
    have e1 := card_union_le (W 0 ∪ W 1 ∪ W 2) (W 3)
    have e2 := card_union_le (W 0 ∪ W 1) (W 2)
    have e3 := card_union_le (W 0) (W 1)
    omega
  have hPA : W 2 ∪ W 3 ⊆ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := by
    intro x hx
    rw [mem_X_iff]
    rcases mem_union.mp hx with h | h
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hPB : W 1 ∪ W 3 ⊆ W 0 ∪ W 1 ∪ W 2 ∪ W 3 := by
    intro x hx
    rw [mem_X_iff]
    rcases mem_union.mp hx with h | h
    · exact ⟨1, h⟩
    · exact ⟨3, h⟩
  have hfilt : (G.powerset ×ˢ G.powerset).filter (fun AB =>
      ∀ i, W i ⊆ G.filter (fun x => color AB.1 AB.2 x = i)) =
      (G.powerset.filter (fun A => A ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 2 ∪ W 3)) ×ˢ
        (G.powerset.filter (fun B => B ∩ (W 0 ∪ W 1 ∪ W 2 ∪ W 3) = W 1 ∪ W 3)) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product]
    rw [good_iff G A B W hW (fun i => (hWG i).1)]
    tauto
  rw [hfilt, card_product, card_trace G _ _ hXG hPA, card_trace G _ _ hXG hPB]
  have hXle := card_le_card hXG
  calc 2 ^ G.card * 2 ^ G.card = 2 ^ (G.card + G.card) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (32 + (G.card - (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card) +
          (G.card - (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ 16 * (2 ^ (G.card - (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card) *
          2 ^ (G.card - (W 0 ∪ W 1 ∪ W 2 ∪ W 3).card)) := by
        rw [pow_add, pow_add, mul_assoc]
        norm_num

theorem color4 (J : Finset ι) (G : Finset α) (W : ι → Fin 4 → Finset α)
    (hW : ∀ L ∈ J, Pairwise (fun i j => Disjoint (W L i) (W L j)) ∧
      ∀ i, W L i ⊆ G ∧ (W L i).card ≤ 4) :
    ∃ V : Fin 4 → Finset α, (∀ i, V i ⊆ G) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∃ K ⊆ J, J.card ≤ 4 ^ 16 * K.card ∧ ∀ L ∈ K, ∀ i, W L i ⊆ V i := by
  classical
  have hsum : ∑ AB ∈ G.powerset ×ˢ G.powerset, J.card ≤
      ∑ AB ∈ G.powerset ×ˢ G.powerset, 4 ^ 16 * (J.filter (fun L =>
        ∀ i, W L i ⊆ G.filter (fun x => color AB.1 AB.2 x = i))).card := by
    rw [sum_const, card_product, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ G.card * 2 ^ G.card * J.card = ∑ L ∈ J, 2 ^ G.card * 2 ^ G.card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ J, 4 ^ 16 * ∑ AB ∈ G.powerset ×ˢ G.powerset,
            if ∀ i, W L i ⊆ G.filter (fun x => color AB.1 AB.2 x = i) then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_good G (W L) (hW L hL).1 (hW L hL).2
  obtain ⟨AB, _, hle⟩ := exists_le_of_sum_le
    ⟨(∅, ∅), mem_product.mpr ⟨empty_mem_powerset G, empty_mem_powerset G⟩⟩ hsum
  refine ⟨fun i => G.filter (fun x => color AB.1 AB.2 x = i), fun i => filter_subset _ _, ?_, _,
    filter_subset _ _, hle, fun L hL => (mem_filter.mp hL).2⟩
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  exact hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2)

/-- The class of `b` among four disjoint sets (3 when `b` lies in none of them). -/
def cls (V : Fin 4 → Finset α) (b : α) : Fin 4 :=
  if b ∈ V 0 then 0 else if b ∈ V 1 then 1 else if b ∈ V 2 then 2 else 3

theorem cls_eq (V : Fin 4 → Finset α) (hV : Pairwise (fun i j => Disjoint (V i) (V j)))
    {b : α} {r : Fin 4} (hb : b ∈ V r) : cls V b = r := by
  have key : ∀ s : Fin 4, b ∈ V s → s = r := fun s hs => by
    by_contra hne
    exact disjoint_left.mp (hV hne) hs hb
  unfold cls
  split_ifs with h0 h1 h2
  · exact key 0 h0
  · exact key 1 h1
  · exact key 2 h2
  · fin_cases r <;> simp_all

theorem main16 {P Q I : Type} [DecidableEq Q] (A : Finset I) (E : I → Finset P)
    (a : P → Fin 4 → Q)
    (hA : ∀ i ∈ A, (E i).card = 4 ∧ Set.InjOn (fun x : P × Fin 4 => a x.1 x.2) {x | x.1 ∈ E i}) :
    ∃ c : Q → Fin 4 × Fin 4, ∃ T ⊆ A, A.card ≤ 16 ^ 16 * T.card ∧
      ∀ i ∈ T, ∀ r : Fin 4, ∃ p ∈ E i, ∀ j, c (a p j) = (r, j) := by
  rcases A.eq_empty_or_nonempty with hAe | ⟨i0, hi0⟩
  · subst hAe
    exact ⟨fun _ => (0, 0), ∅, empty_subset _, by simp, fun i hi => absurd hi (notMem_empty i)⟩
  obtain ⟨x0, -⟩ : (E i0).Nonempty := card_pos.mp (by rw [(hA i0 hi0).1]; norm_num)
  have hex : ∀ i, ∃ e : Fin 4 → P, i ∈ A → (∀ r, e r ∈ E i) ∧ Function.Injective e := by
    intro i
    by_cases hi : i ∈ A
    · have hc : Fintype.card (E i) = 4 := by
        rw [Fintype.card_coe]
        exact (hA i hi).1
      refine ⟨fun r => ((Fintype.equivFinOfCardEq hc).symm r).1, fun _ => ⟨fun r =>
        ((Fintype.equivFinOfCardEq hc).symm r).2, fun r s h => ?_⟩⟩
      exact (Fintype.equivFinOfCardEq hc).symm.injective (Subtype.ext h)
    · exact ⟨fun _ => x0, fun h => absurd h hi⟩
  choose e he using hex
  have hinj : ∀ i ∈ A, ∀ r j r' j', a (e i r) j = a (e i r') j' → r = r' ∧ j = j' := by
    intro i hi r j r' j' h
    have h1 : (e i r, j) ∈ {x : P × Fin 4 | x.1 ∈ E i} := ((he i hi).1 r : _)
    have h2 : (e i r', j') ∈ {x : P × Fin 4 | x.1 ∈ E i} := ((he i hi).1 r' : _)
    have h3 := (hA i hi).2 h1 h2 h
    simp only [Prod.mk.injEq] at h3
    exact ⟨(he i hi).2 h3.1, h3.2⟩
  let G : Finset Q := A.biUnion (fun i => univ.biUnion (fun r => univ.image (fun j => a (e i r) j)))
  have hmemG : ∀ i ∈ A, ∀ r j, a (e i r) j ∈ G := by
    intro i hi r j
    exact mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨r, mem_univ _, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩
  have hrow : ∀ i ∈ A, Pairwise (fun r r' => Disjoint (univ.image (fun j => a (e i r) j))
      (univ.image (fun j => a (e i r') j))) ∧
      ∀ r, univ.image (fun j => a (e i r) j) ⊆ G ∧ (univ.image (fun j => a (e i r) j)).card ≤ 4 := by
    intro i hi
    refine ⟨fun r r' hrr => ?_, fun r => ⟨?_, ?_⟩⟩
    · refine disjoint_left.mpr ?_
      intro b hb hb'
      obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      obtain ⟨j', -, hj'⟩ := mem_image.mp hb'
      exact hrr (hinj i hi r' j' r j hj').1.symm
    · intro b hb
      obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      exact hmemG i hi r j
    · exact card_image_le.trans (by simp)
  have hcol : ∀ i ∈ A, Pairwise (fun j j' => Disjoint (univ.image (fun r => a (e i r) j))
      (univ.image (fun r => a (e i r) j'))) ∧
      ∀ j, univ.image (fun r => a (e i r) j) ⊆ G ∧ (univ.image (fun r => a (e i r) j)).card ≤ 4 := by
    intro i hi
    refine ⟨fun j j' hjj => ?_, fun j => ⟨?_, ?_⟩⟩
    · refine disjoint_left.mpr ?_
      intro b hb hb'
      obtain ⟨r, -, rfl⟩ := mem_image.mp hb
      obtain ⟨r', -, hr'⟩ := mem_image.mp hb'
      exact hjj (hinj i hi r' j' r j hr').2.symm
    · intro b hb
      obtain ⟨r, -, rfl⟩ := mem_image.mp hb
      exact hmemG i hi r j
    · exact card_image_le.trans (by simp)
  obtain ⟨V1, -, hV1, K1, hK1A, hK1, hK1W⟩ :=
    color4 A G (fun i r => univ.image (fun j => a (e i r) j)) hrow
  obtain ⟨V2, -, hV2, K2, hK2K1, hK2, hK2W⟩ :=
    color4 K1 G (fun i j => univ.image (fun r => a (e i r) j)) (fun i hi => hcol i (hK1A hi))
  refine ⟨fun b => (cls V1 b, cls V2 b), K2, hK2K1.trans hK1A, ?_, ?_⟩
  · calc A.card ≤ 4 ^ 16 * K1.card := hK1
      _ ≤ 4 ^ 16 * (4 ^ 16 * K2.card) := Nat.mul_le_mul_left _ hK2
      _ = 16 ^ 16 * K2.card := by ring
  · intro i hi r
    have hiA : i ∈ A := hK1A (hK2K1 hi)
    refine ⟨e i r, (he i hiA).1 r, fun j => ?_⟩
    have h1 : a (e i r) j ∈ V1 r :=
      hK1W i (hK2K1 hi) r (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    have h2 : a (e i r) j ∈ V2 j := hK2W i hi j (mem_image.mpr ⟨r, mem_univ _, rfl⟩)
    simp only [cls_eq V1 hV1 h1, cls_eq V2 hV2 h2]

end OMAStepE101Color16

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2.H2 := by
  intro P Q I A E a hA
  classical
  exact OMAStepE101Color16.main16 A E a hA
