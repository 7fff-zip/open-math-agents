import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1

/-! Splits M=156 (second-largest at most 152) into <=150, 151, and 152. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∀ y ∈ A.erase 156, y ≤ 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∃ y ∈ A.erase 156, 151 ≤ y) →
    (∀ y ∈ A.erase 156, y ≤ 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∃ y ∈ A.erase 156, 152 ≤ y) →
    (∀ y ∈ A.erase 156, y ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1.H3 := by
  classical
  intro h1 h2 h3 A hA hm hle152 hc hsq hsum htwo
  by_cases c2 : ∃ y ∈ A.erase 156, 152 ≤ y
  · exact h3 A hA hm c2 hle152 hc hsq hsum htwo
  · have hle151 : ∀ y ∈ A.erase 156, y ≤ 151 := by
      intro y hy; by_contra hgt; exact c2 ⟨y, hy, by omega⟩
    by_cases c1 : ∃ y ∈ A.erase 156, 151 ≤ y
    · exact h2 A hA hm c1 hle151 hc hsq hsum htwo
    · refine h1 A hA hm (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt; exact c1 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1_H3_R1
