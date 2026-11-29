import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# Euler Quadratic-Residue Obstruction on Reduced Exponents (`R2`)

If an odd prime `p` divides `1 + q ^ e` with `Even e`, then `-1` is a square in `ZMod p`,
forcing `p % 4 = 1`. Applying this to the two Fermat-reduced exponents in
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2` forces `p % 4 = 1` whenever either
reduced exponent is even.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2

/-- Euler's quadratic-residue obstruction: an even-exponent shift `1 + q ^ r` has only
`1 mod 4` odd prime divisors. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → Even r → p ∣ 1 + q ^ r → p % 4 = 1

/-- Odd common-divisor bound equipped with Euler's `p % 4 = 1` criterion whenever either
Fermat-reduced exponent is even. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) →
      ((Even (n.factorization q % (p - 1)) ∨ Even (n.factorization r % (p - 1))) → p % 4 = 1) →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2 := by
  intro heuler hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf => ?_⟩
  refine hB n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf ?_
  rintro (hqev | hrev)
  · exact heuler p q (n.factorization q % (p - 1)) hp hodd hqev hqf
  · exact heuler p r (n.factorization r % (p - 1)) hp hodd hrev hrf

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2
