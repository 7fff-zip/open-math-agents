import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# Positivity, Coprimality, and Euler Square Criterion for Six-Factor Solutions (`R2`)

If an odd prime `p` satisfies `p ^ 2 ∣ 1 + q ^ e`, then `p ∣ 1 + q ^ e`, forcing `0 < e`,
`Nat.Coprime q p`, and (whenever `Even e`) `p % 4 = 1`. Applying this to
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1.H2` equips the six-factor odd-prime bound
with these three arithmetic obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2

/-- For an odd prime `p`, `p ^ 2 ∣ 1 + q ^ e` forces `0 < e`, `Nat.Coprime q p`, and
`Even e → p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ e →
    0 < e ∧ Nat.Coprime q p ∧ (Even e → p % 4 = 1)

/-- Six-factor odd-prime bound equipped with exponent positivity, coprimality, and Euler's
`p % 4 = 1` obstruction. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    6 ≤ n.primeFactors.card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q →
      0 < n.factorization q →
      Nat.Coprime q p →
      (Even (n.factorization q) → p % 4 = 1) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro hloc hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard h6 p hp hodd q hq hdvd => ?_⟩
  obtain ⟨hpos, hcop, hev⟩ := hloc p q (n.factorization q) hp hodd hdvd
  exact hA n hn hcard h6 p hp hodd q hq hdvd hpos hcop hev

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2
