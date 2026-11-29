import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1

/-- Odd 2-adic exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 2 % 2 = 1 → n.factorization 2 ≤ A

/-- Even 2-adic exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 2 % 2 = 0 → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hs => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (n.factorization 2) with he | ho
  · exact (hB n hn hs he).trans (le_max_right A B)
  · exact (hA n hn hs ho).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1
