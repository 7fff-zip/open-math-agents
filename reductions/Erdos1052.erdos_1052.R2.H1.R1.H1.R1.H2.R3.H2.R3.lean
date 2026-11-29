import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
# Multiplicative-Order Parity of `2` Modulo `p` for Shared Seed Powers (`R3`)

If an odd prime `p` divides `2 ^ r + 1`, then `(2 : ZMod p)` has multiplicative order dividing
both `p - 1` and `2 * r` while not dividing `r`. Applying this to the Fermat-reduced exponent
`r = v_2(n) % (p - 1)` equips `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3.H2` with the
exact multiplicative-order parity data of `2` modulo `p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3

/-- Odd prime divisor `p ∣ 2 ^ r + 1` forces the multiplicative-order parity conditions for
`(2 : ZMod p)`. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ r + 1 →
    orderOf (2 : ZMod p) ≠ 0 ∧ orderOf (2 : ZMod p) ∣ p - 1 ∧
    orderOf (2 : ZMod p) ∣ 2 * r ∧ ¬ orderOf (2 : ZMod p) ∣ r

/-- Uniform shared seed prime-power bound equipped with the multiplicative order of `2` mod `p`. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ p ∈ R, p ∣ 2 ^ n.factorization 2 + 1 →
      0 < n.factorization 2 →
      2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 →
      p ∣ 2 ^ (n.factorization 2 % (p - 1)) + 1 →
      orderOf (2 : ZMod p) ≠ 0 →
      orderOf (2 : ZMod p) ∣ p - 1 →
      orderOf (2 : ZMod p) ∣ 2 * (n.factorization 2 % (p - 1)) →
      ¬ orderOf (2 : ZMod p) ∣ (n.factorization 2 % (p - 1)) →
      p ^ min (n.factorization p) ((2 ^ n.factorization 2 + 1).factorization p) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3.H2 := by
  intro hord hcore
  obtain ⟨M, hM⟩ := hcore
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  intro hS4 p hpR hdvd hpos h2a hferm
  obtain ⟨hpn, hodd, _⟩ := Finset.mem_filter.mp hpR
  have hprime := Nat.prime_of_mem_primeFactors hpn
  obtain ⟨ho0, hdiv, hd2, hnd⟩ := hord p (n.factorization 2 % (p - 1)) hprime hodd hferm
  exact hM n hn hS4 p hpR hdvd hpos h2a hferm ho0 hdiv hd2 hnd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3
