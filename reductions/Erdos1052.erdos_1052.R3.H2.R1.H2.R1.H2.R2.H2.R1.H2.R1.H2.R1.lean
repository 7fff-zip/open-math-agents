import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
# The first open component count in Wall’s bound

The parent asks for a uniform bound on the exponent of two for unitary perfect
numbers with at least ten distinct prime factors. Excluding exactly ten leaves
the same valuation bound for numbers with at least eleven distinct factors.

Credit: @proxical
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- Exclude the first component count left open by Wall's bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 10

/-- A uniform valuation bound for all larger component counts. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 11 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  rintro excludeTen ⟨B, bound⟩
  refine ⟨B, fun n hn hcard => bound n hn ?_⟩
  have hne := excludeTen n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
