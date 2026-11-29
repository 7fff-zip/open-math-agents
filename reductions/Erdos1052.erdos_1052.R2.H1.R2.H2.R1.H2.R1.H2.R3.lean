import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Multiplicative-Order Parity and Fermat Reduction for LTE Depth Bound (`R3`)

If an odd prime `p` divides `1 + q ^ e`, then `(q : ZMod p)` has nonzero multiplicative order
dividing `p - 1` and `2 * e` while not dividing `e`, and Fermat's Little Theorem yields
`p ∣ 1 + q ^ (e % (p - 1))`. Applying this to
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H2` equips the LTE depth bound with both
Fermat reduction and multiplicative-order parity.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3

/-- Divisibility `p ∣ 1 + q ^ e` for an odd prime `p` forces Fermat-reduced divisibility and
multiplicative-order parity in `ZMod p`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ e →
    p ∣ 1 + q ^ (e % (p - 1)) ∧
    orderOf (q : ZMod p) ∣ p - 1 ∧
    orderOf (q : ZMod p) ∣ 2 * e ∧
    ¬ orderOf (q : ZMod p) ∣ e

/-- LTE depth bound equipped with Fermat exponent reduction and multiplicative-order parity. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      p ∣ 1 + q ^ n.factorization q →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      orderOf (q : ZMod p) ∣ p - 1 →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
        (n.factorization q).factorization p ≤ D ∧
        (1 + q ^ (n.factorization q / p ^ (n.factorization q).factorization p)).factorization p ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro hord hcore
  obtain ⟨D, hD⟩ := hcore
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp hdvd => ?_⟩
  obtain ⟨hferm, hdiv, hd2, hnd⟩ := hord p q (n.factorization q) hp hodd hdvd
  exact hD n hn hcard p hp hodd q hq hqp hdvd hferm hdiv hd2 hnd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3
