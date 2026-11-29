import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Multiplicative-Order Parity Reformulation of Parity-Split Sources (`R3`)

For an odd prime `p`, `p ∣ 1 + q ^ r` is equivalent to `(q : ZMod p)` having nonzero
multiplicative order dividing `2 * r` and not dividing `r`. We restate both the odd-residue
and even-residue source filters in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2`
directly via this multiplicative-order parity predicate.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3

open scoped Classical

/-- Exact multiplicative-order parity characterization of `p ∣ 1 + q ^ r` for odd primes `p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 →
    (p ∣ 1 + q ^ r ↔
      orderOf (q : ZMod p) ≠ 0 ∧
      orderOf (q : ZMod p) ∣ 2 * r ∧
      ¬ orderOf (q : ZMod p) ∣ r)

/-- Parity-split source-count bound expressed via multiplicative orders in `ZMod p`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)))).card +
      (if p % 4 = 1 then
        (n.primeFactors.filter (fun q => q ≠ p ∧
          Even (n.factorization q % (p - 1)) ∧
          orderOf (q : ZMod p) ≠ 0 ∧
          orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
          ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)))).card
       else 0) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2 := by
  intro heqv hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hodd_eq :
      n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) =
      n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))) := by
    apply Finset.filter_congr
    intro q _
    exact and_congr_right fun _ => and_congr_right fun _ => heqv p q (n.factorization q % (p - 1)) hp hodd
  have heven_eq :
      n.primeFactors.filter (fun q => q ≠ p ∧
        Even (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) =
      n.primeFactors.filter (fun q => q ≠ p ∧
        Even (n.factorization q % (p - 1)) ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))) := by
    apply Finset.filter_congr
    intro q _
    exact and_congr_right fun _ => and_congr_right fun _ => heqv p q (n.factorization q % (p - 1)) hp hodd
  rw [hodd_eq, heven_eq]
  exact hK n hn hcard p hp hodd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3
