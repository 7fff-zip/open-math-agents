import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R2.H1: thinning against conflict sets of size at most 2.
-- For R inside V let keep R be the points p of R whose conflict set D p misses R; keep R has no
-- conflicts. A four-point set E i (conflict-free, with conflict sets disjoint from it) lies in
-- keep R exactly when R meets B = E i u (V n (union of the D p, p in E i)) in E i, and |B| <= 12, so
-- this happens for 2 ^ (|V| - |B|) >= 2 ^ |V| / 4096 of the R inside V. Averaging over R gives one
-- with |I| <= 4096 times the number of i with E i inside keep R.

namespace OMAStepE101ConflictThin

open Finset

variable {α ι : Type} [DecidableEq α]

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

/-- The points of `R` whose conflict set misses `R`. -/
def keep (D : α → Finset α) (R : Finset α) : Finset α :=
  R.filter (fun p => Disjoint (D p) R)

theorem keep_iff (V : Finset α) (D : α → Finset α) (e R : Finset α)
    (hed : ∀ p ∈ e, Disjoint e (D p)) (hR : R ⊆ V) :
    e ⊆ keep D R ↔ R ∩ (e ∪ (V ∩ e.biUnion D)) = e := by
  constructor
  · intro h
    ext x
    simp only [mem_inter, mem_union, mem_biUnion]
    constructor
    · rintro ⟨hxR, hx | ⟨_, p, hp, hxp⟩⟩
      · exact hx
      · exfalso
        have hp' : p ∈ R ∧ Disjoint (D p) R := mem_filter.mp (h hp)
        exact disjoint_left.mp hp'.2 hxp hxR
    · intro hx
      have hx' : x ∈ R ∧ Disjoint (D x) R := mem_filter.mp (h hx)
      exact ⟨hx'.1, Or.inl hx⟩
  · intro h p hp
    have hpR : p ∈ R := by
      have hmem : p ∈ R ∩ (e ∪ (V ∩ e.biUnion D)) := by
        rw [h]
        exact hp
      exact (mem_inter.mp hmem).1
    show p ∈ R.filter (fun p => Disjoint (D p) R)
    refine mem_filter.mpr ⟨hpR, ?_⟩
    rw [disjoint_left]
    intro x hxD hxR
    have hx : x ∈ R ∩ (e ∪ (V ∩ e.biUnion D)) :=
      mem_inter.mpr ⟨hxR, mem_union_right _ (mem_inter.mpr ⟨hR hxR, mem_biUnion.mpr ⟨p, hp, hxD⟩⟩)⟩
    rw [h] at hx
    exact disjoint_left.mp (hed p hp) hx hxD

theorem card_B (V : Finset α) (D : α → Finset α) (e : Finset α) (heV : e ⊆ V) (he4 : e.card = 4)
    (hD : ∀ p ∈ V, (D p).card ≤ 2) : (e ∪ (V ∩ e.biUnion D)).card ≤ 12 := by
  calc (e ∪ (V ∩ e.biUnion D)).card ≤ e.card + (V ∩ e.biUnion D).card := card_union_le _ _
    _ ≤ 4 + (e.biUnion D).card := by
        rw [he4]
        exact Nat.add_le_add_left (card_le_card inter_subset_right) 4
    _ ≤ 4 + ∑ p ∈ e, (D p).card := Nat.add_le_add_left card_biUnion_le 4
    _ ≤ 4 + ∑ p ∈ e, 2 := Nat.add_le_add_left (sum_le_sum (fun p hp => hD p (heV hp))) 4
    _ = 12 := by rw [sum_const, he4, smul_eq_mul]

theorem key_count (V : Finset α) (D : α → Finset α) (e : Finset α) (heV : e ⊆ V)
    (he4 : e.card = 4) (hed : ∀ p ∈ e, Disjoint e (D p)) (hD : ∀ p ∈ V, (D p).card ≤ 2) :
    2 ^ V.card ≤ 4096 * (V.powerset.filter (fun R => e ⊆ keep D R)).card := by
  have hBV : e ∪ (V ∩ e.biUnion D) ⊆ V := union_subset heV inter_subset_left
  have heB : e ⊆ e ∪ (V ∩ e.biUnion D) := subset_union_left
  have hB12 := card_B V D e heV he4 hD
  have hBle := card_le_card hBV
  have hcount : (V.powerset.filter (fun R => e ⊆ keep D R)).card =
      2 ^ (V.card - (e ∪ (V ∩ e.biUnion D)).card) := by
    rw [← card_trace V (e ∪ (V ∩ e.biUnion D)) e hBV heB]
    apply congrArg Finset.card
    apply filter_congr
    intro R hR
    exact keep_iff V D e R hed (mem_powerset.mp hR)
  rw [hcount]
  calc 2 ^ V.card ≤ 2 ^ (12 + (V.card - (e ∪ (V ∩ e.biUnion D)).card)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4096 * 2 ^ (V.card - (e ∪ (V ∩ e.biUnion D)).card) := by
        rw [pow_add]
        norm_num

theorem conflict_thin (V : Finset α) (I : Finset ι) (D : α → Finset α) (E : ι → Finset α)
    (hD : ∀ p ∈ V, (D p).card ≤ 2)
    (hE : ∀ i ∈ I, E i ⊆ V ∧ (E i).card = 4 ∧ ∀ p ∈ E i, Disjoint (E i) (D p)) :
    ∃ U ⊆ V, (∀ p ∈ U, Disjoint U (D p)) ∧
      I.card ≤ 4096 * (I.filter (fun i => E i ⊆ U)).card := by
  have hsum : ∑ R ∈ V.powerset, I.card ≤
      ∑ R ∈ V.powerset, 4096 * (I.filter (fun i => E i ⊆ keep D R)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ V.card * I.card = ∑ i ∈ I, 2 ^ V.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, 4096 * ∑ R ∈ V.powerset, if E i ⊆ keep D R then 1 else 0 := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h1, h2, h3⟩ := hE i hi
          rw [← card_filter]
          exact key_count V D (E i) h1 h2 h3 hD
  obtain ⟨R, hR, hle⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset V⟩ hsum
  have hRV := mem_powerset.mp hR
  refine ⟨keep D R, (filter_subset _ _).trans hRV, fun p hp => ?_, hle⟩
  have hp' : p ∈ R ∧ Disjoint (D p) R := mem_filter.mp hp
  exact (disjoint_of_subset_right (filter_subset _ _) hp'.2).symm

end OMAStepE101ConflictThin

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro α ι _ W A E N hE hN hdis
  obtain ⟨X, hXW, hXdis, hcard⟩ := OMAStepE101ConflictThin.conflict_thin W A N E
    (fun p hp => (hN p hp).2) (fun i hi => ⟨(hE i hi).1, (hE i hi).2, hdis i hi⟩)
  exact ⟨X, hXW, fun x hx => (hXdis x hx).symm, hcard⟩
