import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R2.H2: a random 4-coloring keeps a 4^-16 share. A pair
-- (A, B) of subsets of G colors x by (x in A, x in B), giving four disjoint classes V i inside G. For a
-- member L of J, the condition W L i inside V i for all i says exactly that A and B have prescribed
-- traces on X = W L 0 u ... u W L 3, a set of at most 16 points, so it holds for 2 ^ (|G| - |X|) choices
-- of A times as many of B, at least 4 ^ |G| / 4 ^ 16 pairs. Averaging over the 4 ^ |G| pairs gives
-- one keeping at least |J| / 4 ^ 16 members.

namespace OMAStepE101Color4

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

end OMAStepE101Color4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2.H2 := by
  intro G J W hW
  classical
  exact OMAStepE101Color4.color4 J G W (fun L hL => ⟨(hW L hL).2, (hW L hL).1⟩)
