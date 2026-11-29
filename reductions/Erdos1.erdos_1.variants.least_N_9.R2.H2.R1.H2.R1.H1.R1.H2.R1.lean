import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H1.R1.H2 (exact maximum 157,
second-largest element in 153..154) into the two slices with second-largest element exactly 153
and exactly 154. Measured with the free-mask search of the sibling slice proofs (the engine of
upstream pull request #75236, with the envelope bounds recomputed for maximum 157), the whole
step is about 35 million search nodes, too many for one file under the checker's time limit;
the two slices are about 16 and 19 million nodes, each within the size of one slice proof. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

/-- Nine-element candidates of exact maximum 157 with second-largest element exactly 153. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 157 → 157 ∈ A → (∃ y ∈ A.erase 157, 153 ≤ y) →
    (∀ y ∈ A.erase 157, y ≤ 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 157 with second-largest element exactly 154. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 157 → 157 ∈ A → (∃ y ∈ A.erase 157, 154 ≤ y) →
    (∀ y ∈ A.erase 157, y ≤ 154) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 A hA hm hex hle hc hsq hsum htwo
  by_cases c : ∃ y ∈ A.erase 157, 154 ≤ y
  · exact h2 A hA hm c hle hc hsq hsum htwo
  · refine h1 A hA hm hex (fun y hy => ?_) hc hsq hsum htwo
    by_contra hgt
    exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1_H2_R1
