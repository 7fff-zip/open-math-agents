import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1

/-! Splits M=156 (second-largest in 153..155) into 153, 154, and 155. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∃ y ∈ A.erase 156, 153 ≤ y) →
    (∀ y ∈ A.erase 156, y ≤ 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∃ y ∈ A.erase 156, 154 ≤ y) →
    (∀ y ∈ A.erase 156, y ≤ 154) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → 155 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 A hA hm hex hc hsq hsum htwo
  by_cases h155 : 155 ∈ A
  · exact h3 A hA hm h155 hc hsq hsum htwo
  · have hle154 : ∀ y ∈ A.erase 156, y ≤ 154 := by
      intro y hy
      have hyA : y ∈ A := mem_of_mem_erase hy
      have hy_ne156 : y ≠ 156 := (mem_erase.mp hy).1
      have hy_ne155 : y ≠ 155 := fun he => h155 (he ▸ hyA)
      have hy_le : y ≤ 156 := (mem_Icc.mp (hA hyA)).2
      omega
    by_cases c2 : ∃ y ∈ A.erase 156, 154 ≤ y
    · exact h2 A hA hm c2 hle154 hc hsq hsum htwo
    · refine h1 A hA hm hex (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt; exact c2 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H4_R1
