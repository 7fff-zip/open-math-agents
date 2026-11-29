import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H3.R1.H1 (exact maximum 154, all other
elements at most 150) into two slices by the second-largest element: at most 147, and 148..150.
Measured with the free-mask search of the sibling slice proofs, the whole step is about 33 million
search nodes, too many for one file under the checker's time limit; the two slices are about 15
and 18 million nodes, each within the size of slice proofs already checked for this family. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H1_R1

open Finset

/-- Nine-element candidates of exact maximum 154 with all other elements at most 147. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → (∀ y ∈ A.erase 154, y ≤ 147) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 154 with second-largest element in 148..150. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → (∃ y ∈ A.erase 154, 148 ≤ y) →
    (∀ y ∈ A.erase 154, y ≤ 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro h1 h2 A hA hm hle hc hsq hsum htwo
  by_cases c : ∃ y ∈ A.erase 154, 148 ≤ y
  · exact h2 A hA hm c hle hc hsq hsum htwo
  · refine h1 A hA hm (fun y hy => ?_) hc hsq hsum htwo
    by_contra hgt
    exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H1_R1
