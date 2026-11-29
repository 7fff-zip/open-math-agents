import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3
import Mathlib

/-!
# Coprimality and Multiplicative-Order Refinement for 2-Adic Filtered Sources (`R3`)

Every source `q` with `p ∣ 1 + q ^ r` for an odd prime `p` satisfies `Nat.Coprime q p`,
`orderOf (q : ZMod p) ∣ p - 1`, `orderOf (q : ZMod p) ∣ 2 * r`, and `¬ orderOf (q : ZMod p) ∣ r`.
We intersect the 2-adic source filter in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3.H2`
with these exact multiplicative-order constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3

open scoped Classical

/-- Divisibility `p ∣ 1 + q ^ r` for an odd prime `p` forces coprimality and the
multiplicative-order parity conditions in `ZMod p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r →
    Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1 ∧
    orderOf (q : ZMod p) ∣ 2 * r ∧ ¬ orderOf (q : ZMod p) ∣ r

/-- Uniform source-count bound refined with coprimality and multiplicative-order parity. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧
        2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
        Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3.H2 := by
  intro hord hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hsub :
      n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧
        2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) ⊆
      n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧
        2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
        Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) := by
    intro q hq
    obtain ⟨hqn, hqp, hpos, h2a, hdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hcop, hferm, hd2, hnd⟩ := hord p q (n.factorization q % (p - 1)) hp hodd hdvd
    exact Finset.mem_filter.mpr ⟨hqn, hqp, hpos, h2a, hcop, hferm, hd2, hnd, hdvd⟩
  exact (Finset.card_le_card hsub).trans (hK n hn hcard p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3
