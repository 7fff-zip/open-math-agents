import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# Positivity of Reduced Exponents and Coprimality for Common Divisors (`R1`)

If an odd prime `p` divides `1 + q ^ r`, then necessarily `0 < r` (otherwise `p ∣ 2`) and
`Nat.Coprime q p` (otherwise `p ∣ 1`). Applying this to both Fermat-reduced divisibilities
in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2` adds positivity of both reduced
exponents together with coprimality of `q` and `r` to `p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1

/-- Any odd prime divisor `p` of `1 + q ^ r` forces `0 < r` and `Nat.Coprime q p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r → 0 < r ∧ Nat.Coprime q p

/-- Odd common-divisor bound equipped with positivity of both Fermat-reduced exponents
and coprimality of both bases to `p`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) →
      0 < n.factorization q % (p - 1) → Nat.Coprime q p →
      0 < n.factorization r % (p - 1) → Nat.Coprime r p → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2 := by
  intro hpos hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf => ?_⟩
  obtain ⟨hqp, hcq⟩ := hpos p q (n.factorization q % (p - 1)) hp hodd hqf
  obtain ⟨hrp, hcr⟩ := hpos p r (n.factorization r % (p - 1)) hp hodd hrf
  exact hB n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf hqp hcq hrp hcr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1
