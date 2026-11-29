import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# Multiplicative-Order Parity in `ZMod (p ^ 2)` for Six-Factor Solutions (`R3`)

If an odd prime `p` satisfies `p ^ 2 ∣ 1 + q ^ e`, then `(q : ZMod (p ^ 2))` has nonzero
multiplicative order dividing both `2 * e` and `p * (p - 1)` while not dividing `e`.
Applying this to `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1.H2` equips the six-factor
odd-prime bound with the multiplicative-order parity conditions in `ZMod (p ^ 2)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R3

/-- Divisibility `p ^ 2 ∣ 1 + q ^ e` for an odd prime `p` forces the multiplicative-order
parity conditions and Euler totient divisibility in `ZMod (p ^ 2)`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ e →
    orderOf (q : ZMod (p ^ 2)) ≠ 0 ∧
    orderOf (q : ZMod (p ^ 2)) ∣ 2 * e ∧
    ¬ orderOf (q : ZMod (p ^ 2)) ∣ e ∧
    orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1)

/-- Six-factor odd-prime bound equipped with multiplicative-order parity in `ZMod (p ^ 2)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    6 ≤ n.primeFactors.card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q →
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro hord hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard h6 p hp hodd q hq hdvd => ?_⟩
  obtain ⟨ho0, ho2, hon, hot⟩ := hord p q (n.factorization q) hp hodd hdvd
  exact hA n hn hcard h6 p hp hodd q hq hdvd ho0 ho2 hon hot

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R3
