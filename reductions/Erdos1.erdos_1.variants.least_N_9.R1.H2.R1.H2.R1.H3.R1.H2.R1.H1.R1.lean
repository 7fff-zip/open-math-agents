import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
third largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-- Candidates with largest element 158, second largest 150, third largest 128 to 146. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 150 ≤ b → b ≤ 150 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) → (∀ x ∈ C, x ≤ 146) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 150, third largest 147 to 149. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 150 ≤ b → b ≤ 150 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 147 ≤ x) → (∀ x ∈ C, x ≤ 149) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  have hall : ∀ x ∈ C, x ≤ 149 := fun x hm => by
    have := Finset.mem_Ico.mp (hCs hm); omega
  by_cases c2 : ∃ x ∈ C, 147 ≤ x
  · exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs c2 hall hsq hsum
  have hall : ∀ x ∈ C, x ≤ 146 := fun x hm => by
    by_contra hc; exact c2 ⟨x, hm, by omega⟩
  exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hall hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
