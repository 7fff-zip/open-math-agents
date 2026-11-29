import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1
-- Credit: @athenasgarden
-- Split on why the admissibility conjunction fails: some member of S is below 128,
-- or every member is at least 128 but some member is below S.card + 3, or every
-- member clears both thresholds and the product over S exceeds 2101 / 2097.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R4

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z < 128) →
    S.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, 128 ≤ z) →
    (∃ z ∈ S, z < S.card + 3) →
    S.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) →
    S.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨max (max K1 K2) K3, ?_⟩
  intro n hn hnsq S hS hnot
  by_cases hA : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z
  · have hB : ¬ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 :=
      fun hb => hnot ⟨hA, hb⟩
    have hlt : (2101 : ℚ) / 2097 <
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := lt_of_not_ge hB
    exact le_trans (h3 n hn hnsq S hS hnot hA hlt) (le_max_right _ _)
  · by_cases hsmall : ∃ z ∈ S, z < 128
    · exact le_trans (h1 n hn hnsq S hS hnot hsmall)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hge : ∀ z ∈ S, 128 ≤ z := by
        intro z hz
        by_contra hc
        exact hsmall ⟨z, hz, by omega⟩
      have hex : ∃ z ∈ S, ¬ (128 ≤ z ∧ S.card + 3 ≤ z) := by
        by_contra hcon
        exact hA (fun z hz => by
          by_contra hp
          exact hcon ⟨z, hz, hp⟩)
      obtain ⟨z, hz, hzw⟩ := hex
      have hzlt : z < S.card + 3 := by
        by_contra hc
        exact hzw ⟨hge z hz, by omega⟩
      exact le_trans (h2 n hn hnsq S hS hnot hge ⟨z, hz, hzlt⟩)
        (le_trans (le_max_right _ _) (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R4
