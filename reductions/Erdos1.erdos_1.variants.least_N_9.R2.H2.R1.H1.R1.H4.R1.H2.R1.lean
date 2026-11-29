import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1

/-! Splits M=155 (second-largest in 153..154) into 153 and 154. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 155 → 155 ∈ A → (∃ y ∈ A.erase 155, 153 ≤ y) →
    (∀ y ∈ A.erase 155, y ≤ 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 155 → 155 ∈ A → 154 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1.H2 := by
  classical
  intro h1 h2 A hA hm hex hc hsq hsum htwo
  by_cases h154 : 154 ∈ A
  · exact h2 A hA hm h154 hc hsq hsum htwo
  · refine h1 A hA hm hex (fun y hy => ?_) hc hsq hsum htwo
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hy_ne155 : y ≠ 155 := (mem_erase.mp hy).1
    have hy_ne154 : y ≠ 154 := fun he => h154 (he ▸ hyA)
    have hy_le : y ≤ 155 := (mem_Icc.mp (hA hyA)).2
    omega

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H2_R1
