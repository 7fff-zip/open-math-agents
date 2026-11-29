import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1

/-- The small-support branch, where Subbarao--Warren's fixed-support analysis applies. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ 5 → n.factorization 2 ≤ A

/-- The complementary branch with at least six distinct prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    6 ≤ n.primeFactors.card → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn => ?_⟩
  by_cases hc : n.primeFactors.card ≤ 5
  · exact (hA n hn hc).trans (le_max_left A B)
  · exact (hB n hn (by omega)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1
