import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H1.R1.H2: two hubs with a large common shadow. With
-- s = |S|, the cherry identity and the degree bound give |B| + (sum of the common shadows) >=
-- |W0| (eta s) ^ 2 >= eta ^ 2 s ^ 3 / 4, and |B| <= s ^ 2 / 16, so the shadows add up to at least
-- eta ^ 2 s ^ 3 / 4 - s ^ 2 / 16. Since W0 and W1 are disjoint inside S and |W0| >= s / 4, the set
-- W1 offDiag has at most (3 s / 4) ^ 2 elements, so the largest shadow is at least
-- 4 eta ^ 2 s / 9 - 1 / 9 >= eta ^ 2 s / 3, using eta ^ 2 s >= 1. The same bound rules out an empty
-- W1 offDiag.

namespace OMAStepE101Hubs

open Finset

theorem avg {E : Type*} (η : ℝ) (s w1 b : ℕ) (W0 : Finset E) (P : Finset (E × E))
    (f : E × E → ℕ) (d : E → ℕ) (hη : 0 < η) (hηS : 1 ≤ η ^ 2 * (s : ℝ))
    (hw : W0.card + w1 ≤ s) (hS4 : s ≤ 4 * W0.card) (hb : 16 * b ≤ s ^ 2)
    (hP : P.card ≤ w1 * w1) (hdeg : ∀ x ∈ W0, η * (s : ℝ) ≤ (d x : ℝ))
    (hid : b + ∑ pq ∈ P, f pq = ∑ x ∈ W0, d x ^ 2) :
    ∃ pq ∈ P, (1 / 3 : ℝ) * η ^ 2 * (s : ℝ) ≤ (f pq : ℝ) := by
  have hs : 0 < (s : ℝ) := by
    by_contra h
    push_neg at h
    have h0 : (s : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hηS
    linarith
  have hsq : (W0.card : ℝ) * (η * s) ^ 2 ≤ ∑ x ∈ W0, ((d x : ℝ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have h1 := hdeg x hx
    have h0 : 0 ≤ η * (s : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    nlinarith
  have hidR : (b : ℝ) + ∑ pq ∈ P, (f pq : ℝ) = ∑ x ∈ W0, ((d x : ℝ)) ^ 2 := by
    exact_mod_cast hid
  have hwR : (W0.card : ℝ) + w1 ≤ s := by exact_mod_cast hw
  have hS4R : (s : ℝ) ≤ 4 * W0.card := by exact_mod_cast hS4
  have hbR : 16 * (b : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hb
  have hPR : (P.card : ℝ) ≤ (w1 : ℝ) * w1 := by exact_mod_cast hP
  have hw1 : (w1 : ℝ) ≤ 3 * s / 4 := by linarith
  have hw1sq : (w1 : ℝ) * w1 ≤ 9 * (s : ℝ) ^ 2 / 16 := by
    have h0 : (0 : ℝ) ≤ w1 := Nat.cast_nonneg _
    nlinarith
  have hcube : (s : ℝ) ^ 2 ≤ η ^ 2 * (s : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hηS (sq_nonneg (s : ℝ))
    nlinarith
  have hW0s : (s : ℝ) / 4 * (η * s) ^ 2 ≤ (W0.card : ℝ) * (η * s) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsum : η ^ 2 * (s : ℝ) ^ 3 / 4 - (s : ℝ) ^ 2 / 16 ≤ ∑ pq ∈ P, (f pq : ℝ) := by
    nlinarith
  by_cases hne : P.Nonempty
  · obtain ⟨pq, hpq, hmax⟩ := exists_max_image P f hne
    refine ⟨pq, hpq, ?_⟩
    have hle : ∑ pq ∈ P, (f pq : ℝ) ≤ (P.card : ℝ) * (f pq : ℝ) := by
      have := sum_le_card_nsmul P (fun pq => (f pq : ℝ)) (f pq : ℝ)
        (fun x hx => by exact_mod_cast hmax x hx)
      rwa [nsmul_eq_mul] at this
    have hg : (0 : ℝ) ≤ f pq := Nat.cast_nonneg _
    have hle2 : (P.card : ℝ) * (f pq : ℝ) ≤ 9 * (s : ℝ) ^ 2 / 16 * (f pq : ℝ) :=
      mul_le_mul_of_nonneg_right (hPR.trans hw1sq) hg
    by_contra hlt
    push_neg at hlt
    have h3 : 9 * (s : ℝ) ^ 2 / 16 * (f pq : ℝ) <
        9 * (s : ℝ) ^ 2 / 16 * ((1 / 3 : ℝ) * η ^ 2 * s) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hsum
    nlinarith [mul_pos hs hs]

end OMAStepE101Hubs

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H2 := by
  intro η S W0 W1 B hη hηS hW0 hW1 hdisj hS4 hB16 hdeg hid
  have hw : W0.card + W1.card ≤ S.card := by
    have h1 := card_union_add_card_inter W0 W1
    rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty, add_zero] at h1
    rw [← h1]
    exact card_le_card (union_subset hW0 hW1)
  have hP : W1.offDiag.card ≤ W1.card * W1.card := by
    rw [offDiag_card]
    exact Nat.sub_le _ _
  obtain ⟨pq, hpq, hbound⟩ := OMAStepE101Hubs.avg η S.card W1.card B.card W0 W1.offDiag _ _
    hη hηS hw hS4 hB16 hP hdeg hid
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  exact ⟨pq.1, hp, pq.2, hq, hne, hbound⟩
