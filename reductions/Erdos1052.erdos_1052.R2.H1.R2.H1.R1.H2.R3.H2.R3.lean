import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# Multiplicative-Order Parity on Fermat-Reduced Exponents (`R3`)

For an odd prime `p`, the divisibility `p ∣ 1 + q ^ r` implies that `(q : ZMod p)` has nonzero
multiplicative order dividing `2 * r` and not dividing `r` (and hence `orderOf (q : ZMod p) ∣ p - 1`).
Applying this to both Fermat-reduced exponents in
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2` equips the common-divisor bound with
multiplicative-order parity constraints on both bases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R3

/-- Divisibility `p ∣ 1 + q ^ r` for an odd prime `p` implies the multiplicative-order parity
condition in `ZMod p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r →
    orderOf (q : ZMod p) ≠ 0 ∧
    orderOf (q : ZMod p) ∣ 2 * r ∧
    ¬ orderOf (q : ZMod p) ∣ r ∧
    orderOf (q : ZMod p) ∣ p - 1

/-- Odd common-divisor bound equipped with multiplicative-order parity on both reduced exponents. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) →
      orderOf (q : ZMod p) ≠ 0 →
      orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) →
      ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) →
      orderOf (q : ZMod p) ∣ p - 1 →
      orderOf (r : ZMod p) ≠ 0 →
      orderOf (r : ZMod p) ∣ 2 * (n.factorization r % (p - 1)) →
      ¬ orderOf (r : ZMod p) ∣ (n.factorization r % (p - 1)) →
      orderOf (r : ZMod p) ∣ p - 1 → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H2 := by
  intro hord hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf => ?_⟩
  obtain ⟨hq0, hq2, hqn, hqf'⟩ := hord p q (n.factorization q % (p - 1)) hp hodd hqf
  obtain ⟨hr0, hr2, hrn, hrf'⟩ := hord p r (n.factorization r % (p - 1)) hp hodd hrf
  exact hB n hn hcard p hp hodd q hq r hr hqr hqd hrd h2a hqf hrf hq0 hq2 hqn hqf' hr0 hr2 hrn hrf'

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R3
