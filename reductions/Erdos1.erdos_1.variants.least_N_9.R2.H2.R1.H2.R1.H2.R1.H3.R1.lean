import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H3 (exact maximum 158,
second-largest element 154 or 155) by the exact second-largest element and by a threshold
on the third-largest element. Each of the four cases is one kernel-checked search of about
twelve million nodes with the free-mask engine used for the maximum 154 slices; the moment
hypotheses of the parent step are not needed and are dropped. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

/-- Maximum 158, second-largest element 154, every further element at most 146. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 154 ∈ A → (∀ y ∈ A.erase 158, y ≤ 154) →
    (∀ y ∈ (A.erase 158).erase 154, y ≤ 146) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 154, third-largest element at least 147. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 154 ∈ A → (∀ y ∈ A.erase 158, y ≤ 154) →
    (∃ y ∈ (A.erase 158).erase 154, 147 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 155, every further element at most 147. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 155 ∈ A → (∀ y ∈ A.erase 158, y ≤ 155) →
    (∀ y ∈ (A.erase 158).erase 155, y ≤ 147) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 155, third-largest element at least 148. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 155 ∈ A → (∀ y ∈ A.erase 158, y ≤ 155) →
    (∃ y ∈ (A.erase 158).erase 155, 148 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 A hA hm hex hle hc _ _ _
  by_cases h155 : 155 ∈ A
  · by_cases c : ∃ y ∈ (A.erase 158).erase 155, 148 ≤ y
    · exact h4 A hA hm h155 hle c hc
    · refine h3 A hA hm h155 hle (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩
  · obtain ⟨y, hy, hy154⟩ := hex
    have hy155 := hle y hy
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hyne : y ≠ 155 := fun e => h155 (e ▸ hyA)
    have hyeq : y = 154 := by omega
    have h154 : 154 ∈ A := hyeq ▸ hyA
    have hle' : ∀ z ∈ A.erase 158, z ≤ 154 := by
      intro z hz
      have hz155 := hle z hz
      have hzne : z ≠ 155 := fun e => h155 (e ▸ mem_of_mem_erase hz)
      omega
    by_cases c : ∃ y ∈ (A.erase 158).erase 154, 147 ≤ y
    · exact h2 A hA hm h154 hle' c hc
    · refine h1 A hA hm h154 hle' (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H3_R1
