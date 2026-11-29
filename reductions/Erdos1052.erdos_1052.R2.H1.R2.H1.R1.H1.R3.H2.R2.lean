import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
# Positivity, Coprimality, and Euler Square Criterion mod `p ^ 2` (`R2`)

If an odd prime `p` satisfies `p ^ 2 ∣ 1 + q ^ r`, then `p ∣ 1 + q ^ r`, which forces `0 < r`,
`Nat.Coprime q p`, and (whenever `Even r`) `p % 4 = 1`. Applying this to the Euler-reduced
exponent in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H2` equips the odd-prime bound
with all three arithmetic invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2

/-- For an odd prime `p`, `p ^ 2 ∣ 1 + q ^ r` forces `0 < r`, `Nat.Coprime q p`, and
`Even r → p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ r →
    0 < r ∧ Nat.Coprime q p ∧ (Even r → p % 4 = 1)

/-- Odd-prime upper bound equipped with reduced-exponent positivity, coprimality, and
Euler's `p % 4 = 1` obstruction. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q →
      2 ^ (padicValNat 2 (n.factorization q) + 1) ∣ p - 1 →
      p ^ 2 ∣ 1 + q ^ (n.factorization q % (p * (p - 1))) →
      0 < n.factorization q % (p * (p - 1)) →
      Nat.Coprime q p →
      (Even (n.factorization q % (p * (p - 1))) → p % 4 = 1) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H2 := by
  intro hloc hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard p hp hodd q hq hdvd h2a heul => ?_⟩
  obtain ⟨hpos, hcop, hev⟩ := hloc p q (n.factorization q % (p * (p - 1))) hp hodd heul
  exact hA n hn hcard p hp hodd q hq hdvd h2a heul hpos hcop hev

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2
