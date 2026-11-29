import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R7.H2.R1.H2.R2.H1: label ownership keeps a 2^-8 share. Every label e is
-- carried by at most two points of U, say by points among f1 e and f2 e. A set T of labels assigns
-- each label the owner f2 e if e is in T and f1 e otherwise, and V T is the set of points of U that
-- own all their labels; two points of V T never share a label, since its owner is unique. For a line L
-- the four points of P L have pairwise disjoint labels, at most 8 in total, and P L lies in V T as
-- soon as T has a prescribed trace on the labels e of P L with f1 e /= f2 e. By the trace count this
-- holds for at least 2 ^ |labels| / 2 ^ 8 sets T, and averaging over all sets T of labels gives one
-- with at least |A| / 256 lines L such that P L lies in V T.

namespace OMAStepE101Owners

open Finset
open scoped Classical

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace {α : Type*} (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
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

variable {α β : Type}

/-- The owner of the label `e` under the choice `T`. -/
noncomputable def owner (f₁ f₂ : β → α) (T : Finset β) (e : β) : α :=
  if e ∈ T then f₂ e else f₁ e

/-- The points of `U` owning all their labels. -/
noncomputable def won (U : Finset α) (W : α → Finset β) (f₁ f₂ : β → α) (T : Finset β) :
    Finset α :=
  U.filter (fun p => ∀ e ∈ W p, owner f₁ f₂ T e = p)

theorem won_disjoint (U : Finset α) (W : α → Finset β) (f₁ f₂ : β → α) (T : Finset β) :
    ∀ p ∈ won U W f₁ f₂ T, ∀ q ∈ won U W f₁ f₂ T, p ≠ q → Disjoint (W p) (W q) := by
  intro p hp q hq hpq
  rw [disjoint_left]
  intro e hep heq
  have h1 := (mem_filter.mp hp).2 e hep
  have h2 := (mem_filter.mp hq).2 e heq
  exact hpq (h1.symm.trans h2)

theorem good_of_trace (U : Finset α) (W : α → Finset β) (f₁ f₂ : β → α)
    (hf : ∀ e, U.filter (fun p => e ∈ W p) ⊆ {f₁ e, f₂ e}) (Q : Finset α) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) (T : Finset β)
    (hT : T ∩ (Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e) =
      ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).filter
        (fun e => ∃ p ∈ Q, e ∈ W p ∧ f₂ e = p)) :
    Q ⊆ won U W f₁ f₂ T := by
  intro p hp
  refine mem_filter.mpr ⟨hQU hp, fun e he => ?_⟩
  have hpH : p ∈ U.filter (fun p => e ∈ W p) := mem_filter.mpr ⟨hQU hp, he⟩
  have hp12 : p = f₁ e ∨ p = f₂ e := by
    have := hf e hpH
    simpa using this
  have heL : e ∈ Q.biUnion W := mem_biUnion.mpr ⟨p, hp, he⟩
  unfold owner
  by_cases h12 : f₁ e = f₂ e
  · have hp1 : p = f₁ e := by
      rcases hp12 with h | h
      · exact h
      · rw [h, h12]
    split_ifs
    · rw [hp1, h12]
    · rw [hp1]
  · have heX : e ∈ (Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e) := mem_filter.mpr ⟨heL, h12⟩
    rcases hp12 with h | h
    · have heY : e ∉ ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).filter
          (fun e => ∃ p ∈ Q, e ∈ W p ∧ f₂ e = p) := by
        intro hY
        obtain ⟨p', hp', hep', hfp'⟩ := (mem_filter.mp hY).2
        have hne : p ≠ p' := by
          rw [h, ← hfp']
          exact h12
        exact disjoint_left.mp (hQ p hp p' hp' hne) he hep'
      have heT : e ∉ T := by
        intro heT
        apply heY
        rw [← hT]
        exact mem_inter.mpr ⟨heT, heX⟩
      rw [if_neg heT, h]
    · have heY : e ∈ ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).filter
          (fun e => ∃ p ∈ Q, e ∈ W p ∧ f₂ e = p) :=
        mem_filter.mpr ⟨heX, p, hp, he, h.symm⟩
      rw [← hT] at heY
      rw [if_pos (mem_inter.mp heY).1, h]

theorem count_good (U : Finset α) (W : α → Finset β) (f₁ f₂ : β → α)
    (hf : ∀ e, U.filter (fun p => e ∈ W p) ⊆ {f₁ e, f₂ e}) (hW2 : ∀ p ∈ U, (W p).card ≤ 2)
    (Q : Finset α) (hQU : Q ⊆ U) (hQ4 : Q.card = 4)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) :
    2 ^ (U.biUnion W).card ≤
      256 * ((U.biUnion W).powerset.filter (fun T => Q ⊆ won U W f₁ f₂ T)).card := by
  have hXΛ : (Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e) ⊆ U.biUnion W :=
    (filter_subset _ _).trans (biUnion_subset_biUnion_of_subset_left W hQU)
  have hYX : ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).filter
      (fun e => ∃ p ∈ Q, e ∈ W p ∧ f₂ e = p) ⊆ (Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e) :=
    filter_subset _ _
  have hX8 : ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).card ≤ 8 := by
    calc ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).card ≤ (Q.biUnion W).card :=
          card_le_card (filter_subset _ _)
      _ ≤ ∑ p ∈ Q, (W p).card := card_biUnion_le
      _ ≤ ∑ p ∈ Q, 2 := sum_le_sum (fun p hp => hW2 p (hQU hp))
      _ = 8 := by rw [sum_const, hQ4, smul_eq_mul]
  have hsub : (U.biUnion W).powerset.filter (fun T => T ∩ (Q.biUnion W).filter
      (fun e => f₁ e ≠ f₂ e) = ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).filter
        (fun e => ∃ p ∈ Q, e ∈ W p ∧ f₂ e = p)) ⊆
      (U.biUnion W).powerset.filter (fun T => Q ⊆ won U W f₁ f₂ T) := by
    intro T hT
    obtain ⟨hTp, hTX⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨hTp, good_of_trace U W f₁ f₂ hf Q hQU hQ T hTX⟩
  have hle := card_le_card hsub
  rw [card_trace (U.biUnion W) _ _ hXΛ hYX] at hle
  have hXle := card_le_card hXΛ
  calc 2 ^ (U.biUnion W).card ≤ 2 ^ (8 + ((U.biUnion W).card -
        ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).card)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 256 * 2 ^ ((U.biUnion W).card - ((Q.biUnion W).filter (fun e => f₁ e ≠ f₂ e)).card) := by
        rw [pow_add]
        norm_num
    _ ≤ 256 * ((U.biUnion W).powerset.filter (fun T => Q ⊆ won U W f₁ f₂ T)).card :=
        Nat.mul_le_mul_left _ hle

theorem main {γ : Type} (U : Finset α) (A : Finset γ) (P : γ → Finset α) (W : α → Finset β)
    (hW2 : ∀ p ∈ U, (W p).card ≤ 2) (hH2 : ∀ e, (U.filter (fun p => e ∈ W p)).card ≤ 2)
    (hA : ∀ L ∈ A, P L ⊆ U ∧ (P L).card = 4 ∧
      ∀ p ∈ P L, ∀ q ∈ P L, p ≠ q → Disjoint (W p) (W q)) :
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) ∧
      A.card ≤ 256 * (A.filter (fun L => P L ⊆ V)).card := by
  rcases A.eq_empty_or_nonempty with hAe | ⟨L0, hL0⟩
  · refine ⟨∅, empty_subset _, fun p hp => absurd hp (notMem_empty p), ?_⟩
    rw [hAe, card_empty]
    exact Nat.zero_le _
  obtain ⟨x0, -⟩ : (P L0).Nonempty := card_pos.mp (by rw [(hA L0 hL0).2.1]; norm_num)
  have : Nonempty α := ⟨x0⟩
  have hex : ∀ e : β, ∃ a b : α, U.filter (fun p => e ∈ W p) ⊆ {a, b} := by
    intro e
    rcases Nat.lt_or_ge (U.filter (fun p => e ∈ W p)).card 2 with h | h
    · obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp
        (by omega : (U.filter (fun p => e ∈ W p)).card ≤ 1)
      exact ⟨a, a, ha.trans (subset_insert _ _)⟩
    · obtain ⟨a, b, -, hab⟩ := card_eq_two.mp (le_antisymm (hH2 e) h)
      exact ⟨a, b, by rw [hab]⟩
  choose f₁ f₂ hf using hex
  have hsum : ∑ T ∈ (U.biUnion W).powerset, A.card ≤ ∑ T ∈ (U.biUnion W).powerset,
      256 * (A.filter (fun L => P L ⊆ won U W f₁ f₂ T)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ (U.biUnion W).card * A.card = ∑ L ∈ A, 2 ^ (U.biUnion W).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ A, 256 * ∑ T ∈ (U.biUnion W).powerset,
            if P L ⊆ won U W f₁ f₂ T then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_good U W f₁ f₂ hf hW2 (P L) (hA L hL).1 (hA L hL).2.1 (hA L hL).2.2
  obtain ⟨T, _, hle⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset _⟩ hsum
  exact ⟨won U W f₁ f₂ T, filter_subset _ _, won_disjoint U W f₁ f₂ T, hle⟩

end OMAStepE101Owners

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R2.H1 := by
  intro α β γ U A P W hW2 hH2 hA
  exact OMAStepE101Owners.main U A P W hW2 hH2 hA
