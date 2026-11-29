import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Coprimality and Fermat Divisibility for Mod-`p` Order-Parity Source Count (`R3`)

For an odd prime `p`, if `(q : ZMod p)` has nonzero multiplicative order dividing `2 * r`
without dividing `r`, then `Nat.Coprime q p` and `orderOf (q : ZMod p) ∣ p - 1`. Intersecting
the source filter in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2` with these two
invariants preserves the set identically.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R3

open scoped Classical

/-- Nonzero order dividing `2 * r` (and not `r`) in `ZMod p` forces `Nat.Coprime q p` and
`orderOf (q : ZMod p) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod p) ≠ 0 →
    orderOf (q : ZMod p) ∣ 2 * r →
    ¬ orderOf (q : ZMod p) ∣ r →
    Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1

/-- Uniform source-count bound refined with coprimality and Fermat divisibility `orderOf ∣ p - 1`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2 := by
  intro hfermat hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hsub :
      n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))) ⊆
      n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1) := by
    intro q hq
    obtain ⟨hqn, hqp, ho0, ho2, hon⟩ := Finset.mem_filter.mp hq
    obtain ⟨hcop, hdiv⟩ := hfermat p q (n.factorization q % (p - 1)) hp hodd ho0 ho2 hon
    exact Finset.mem_filter.mpr ⟨hqn, hqp, ho0, ho2, hon, hcop, hdiv⟩
  exact (Finset.card_le_card hsub).trans (hK n hn hcard p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R3
