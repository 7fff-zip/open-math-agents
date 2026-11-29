import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
second largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-- Candidates with largest element 158, second largest 143. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 143 ≤ b → b ≤ 143 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 144. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 144 ≤ b → b ≤ 144 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 145. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 145 ≤ b → b ≤ 145 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  by_cases c1 : b ≤ 143
  · exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  by_cases c2 : b ≤ 144
  · exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  exact h3 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
