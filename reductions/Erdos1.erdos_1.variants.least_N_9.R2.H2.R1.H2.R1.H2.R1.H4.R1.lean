import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H4 (exact maximum 158,
second-largest element 156 or 157) by the exact second-largest element and by a threshold
on the third-largest element. Each of the four cases is one kernel-checked search of about
fourteen million nodes with the free-mask engine used for the maximum 154 slices; the moment
hypotheses of the parent step are not needed and are dropped. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H4_R1

open Finset

/-- Maximum 158, second-largest element 156, every further element at most 148. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 156 ∈ A → (∀ y ∈ A.erase 158, y ≤ 156) →
    (∀ y ∈ (A.erase 158).erase 156, y ≤ 148) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 156, third-largest element at least 149. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 156 ∈ A → (∀ y ∈ A.erase 158, y ≤ 156) →
    (∃ y ∈ (A.erase 158).erase 156, 149 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 157, every further element at most 148. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 157 ∈ A → (∀ y ∈ A.erase 158, y ≤ 157) →
    (∀ y ∈ (A.erase 158).erase 157, y ≤ 148) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 157, third-largest element at least 149. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 157 ∈ A → (∀ y ∈ A.erase 158, y ≤ 157) →
    (∃ y ∈ (A.erase 158).erase 157, 149 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hm hex hc _ _ _
  have hall : ∀ z ∈ A.erase 158, z ≤ 157 := by
    intro z hz
    have hz1 := (mem_Icc.mp (hA (mem_of_mem_erase hz))).2
    have hz2 := (mem_erase.mp hz).1
    omega
  by_cases h157 : 157 ∈ A
  · by_cases c : ∃ y ∈ (A.erase 158).erase 157, 149 ≤ y
    · exact h4 A hA hm h157 hall c hc
    · refine h3 A hA hm h157 hall (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩
  · obtain ⟨y, hy, hy156⟩ := hex
    have hy157 := hall y hy
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hyne : y ≠ 157 := fun e => h157 (e ▸ hyA)
    have hyeq : y = 156 := by omega
    have h156 : 156 ∈ A := hyeq ▸ hyA
    have hle' : ∀ z ∈ A.erase 158, z ≤ 156 := by
      intro z hz
      have hz157 := hall z hz
      have hzne : z ≠ 157 := fun e => h157 (e ▸ mem_of_mem_erase hz)
      omega
    by_cases c : ∃ y ∈ (A.erase 158).erase 156, 149 ≤ y
    · exact h2 A hA hm h156 hle' c hc
    · refine h1 A hA hm h156 hle' (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H4_R1
