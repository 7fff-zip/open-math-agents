import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H3 (exact maximum 160,
second-largest element 154 or 155) into four slices: the second-largest element b is fixed to
154 or 155, and the third-largest element is either at most 146 or at least 147.

Why this split: with the free-mask search of the sibling slice proofs (the engine of upstream
pull request #75236, with the envelope bounds recomputed for maximum 160: 13, 31, 59, 82, 105,
128, 143 for subsets of 2..8 elements), the whole step is about 64.1 million search nodes
(b = 154: 33.4 million, b = 155: 30.7 million), too many for one file under the checker's time
limit. The four slices measure about 17.4, 16.0, 14.9 and 15.8 million nodes, each within the
size that one kernel-checked file can carry. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H3_R1

open Finset

/-- Nine-element candidates of exact maximum 160 with second-largest element 154 and all
remaining elements at most 146. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 154 ∈ A → (∀ y ∈ A.erase 160, y ≤ 154) →
    (∀ y ∈ (A.erase 160).erase 154, y ≤ 146) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element 154 and
third-largest element at least 147. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 154 ∈ A → (∀ y ∈ A.erase 160, y ≤ 154) →
    (∃ y ∈ (A.erase 160).erase 154, 147 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element 155 and all
remaining elements at most 146. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 155 ∈ A → (∀ y ∈ A.erase 160, y ≤ 155) →
    (∀ y ∈ (A.erase 160).erase 155, y ≤ 146) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element 155 and
third-largest element at least 147. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → 155 ∈ A → (∀ y ∈ A.erase 160, y ≤ 155) →
    (∃ y ∈ (A.erase 160).erase 155, 147 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro h1 h2 h3 h4 A hA hm hex hle hc hsq hsum htwo
  by_cases c155 : 155 ∈ A
  · by_cases c : ∃ y ∈ (A.erase 160).erase 155, 147 ≤ y
    · exact h4 A hA hm c155 hle c hc hsq hsum htwo
    · refine h3 A hA hm c155 hle (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt; exact c ⟨y, hy, by omega⟩
  · have hle' : ∀ y ∈ A.erase 160, y ≤ 154 := by
      intro y hy
      have hy155 := hle y hy
      have hne : y ≠ 155 := by
        intro h; subst h; exact c155 (mem_of_mem_erase hy)
      omega
    have h154 : 154 ∈ A := by
      obtain ⟨y, hy, hy1⟩ := hex
      have hy2 := hle' y hy
      have hy3 : y = 154 := by omega
      subst hy3; exact mem_of_mem_erase hy
    by_cases c : ∃ y ∈ (A.erase 160).erase 154, 147 ≤ y
    · exact h2 A hA hm h154 hle' c hc hsq hsum htwo
    · refine h1 A hA hm h154 hle' (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt; exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H3_R1
