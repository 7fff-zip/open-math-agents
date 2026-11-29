import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
# Multiplicative-Order Parity on Euler-Reduced Exponents mod `p ^ 2` (`R3`)

If an odd prime `p` satisfies `p ^ 2 ∣ 1 + q ^ r`, then `(q : ZMod (p ^ 2))` has nonzero
multiplicative order dividing both `2 * r` and `p * (p - 1)`, while not dividing `r`.
Applying this to the Euler-reduced exponent in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H2`
equips the odd-prime bound with the full multiplicative-order parity data in `ZMod (p ^ 2)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R3

/-- Divisibility `p ^ 2 ∣ 1 + q ^ r` for an odd prime `p` implies the multiplicative-order
parity conditions in `ZMod (p ^ 2)` together with Euler totient divisibility. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ r →
    orderOf (q : ZMod (p ^ 2)) ≠ 0 ∧
    orderOf (q : ZMod (p ^ 2)) ∣ 2 * r ∧
    ¬ orderOf (q : ZMod (p ^ 2)) ∣ r ∧
    orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1)

/-- Odd-prime upper bound equipped with multiplicative-order parity on the Euler-reduced exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q →
      2 ^ (padicValNat 2 (n.factorization q) + 1) ∣ p - 1 →
      p ^ 2 ∣ 1 + q ^ (n.factorization q % (p * (p - 1))) →
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * (n.factorization q % (p * (p - 1))) →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ (n.factorization q % (p * (p - 1))) →
      orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H2 := by
  intro hord hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard p hp hodd q hq hdvd h2a heul => ?_⟩
  obtain ⟨ho0, ho2, hon, hot⟩ := hord p q (n.factorization q % (p * (p - 1))) hp hodd heul
  exact hA n hn hcard p hp hodd q hq hdvd h2a heul ho0 ho2 hon hot

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R3
