import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3
import Mathlib

/-!
# Multiplicative-Order Parity on Base-Level Fermat Exponent (`R3`)

For an odd prime `p`, the Fermat-reduced divisibility `p ∣ 1 + q ^ s` forces `Nat.Coprime q p`,
`orderOf (q : ZMod p) ∣ p - 1`, `orderOf (q : ZMod p) ∣ 2 * s`, and `¬ orderOf (q : ZMod p) ∣ s`.
Applying this to `s = r % (p - 1)` equips `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H2`
with the full base-level multiplicative-order parity data in `ZMod p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R3

/-- Divisibility `p ∣ 1 + q ^ s` for an odd prime `p` forces coprimality and the
multiplicative-order parity conditions in `ZMod p`. -/
def H1 : Prop :=
  ∀ p q s : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ s →
    Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1 ∧
    orderOf (q : ZMod p) ∣ 2 * s ∧ ¬ orderOf (q : ZMod p) ∣ s

/-- Uniform depth-exclusion bound equipped with base-level multiplicative-order parity in `ZMod p`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      let r := n.factorization q % Nat.totient (p ^ (D + 1))
      0 < r → 2 ^ (padicValNat 2 r + 1) ∣ p - 1 → p ∣ 1 + q ^ (r % (p - 1)) →
      Nat.Coprime q p → orderOf (q : ZMod p) ∣ p - 1 →
      orderOf (q : ZMod p) ∣ 2 * (r % (p - 1)) → ¬ orderOf (q : ZMod p) ∣ (r % (p - 1)) →
      ¬ p ^ (D + 1) ∣ 1 + q ^ r

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H2 := by
  intro hord hcore
  obtain ⟨D, hD⟩ := hcore
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp => ?_⟩
  dsimp only
  intro hpos h2a hferm
  obtain ⟨hcop, hdiv, hd2, hnd⟩ :=
    hord p q ((n.factorization q % Nat.totient (p ^ (D + 1))) % (p - 1)) hp hodd hferm
  exact hD n hn hcard p hp hodd q hq hqp hpos h2a hferm hcop hdiv hd2 hnd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R3
