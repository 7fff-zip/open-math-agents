import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1
import Mathlib

/-!
# Odd-part divisibility and two-adic balance for unitary perfect numbers (`Erdos1052.R3.H2.R1.H2.R1.H2.R4`)

`OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1.H2` asks for a uniform upper bound `A` on
`padicValNat 2 n` over all unitary perfect numbers `n` with at least five distinct prime factors.

Separating the prime `p = 2` in the unitary-divisor product identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` yields
`(1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * ordCompl[2] n`
where `a = padicValNat 2 n ≥ 1`. Since `1 + 2 ^ a` is odd and coprime to `2 ^ (a + 1)`:
- `1 + 2 ^ a` divides the odd part `ordCompl[2] n`;
- `2 ^ (a + 1)` divides `∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)`.

This structural decomposition is `H1`. `H2` is the bounded-exponent problem for unitary perfect
numbers with at least five prime factors satisfying these exact 2-adic divisibility constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4

open Finset
open scoped BigOperators

/-- Every unitary perfect number `n` with at least five distinct prime factors is even, has
`1 + 2 ^ (padicValNat 2 n) ∣ ordCompl[2] n`, and satisfies
`2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n ∧
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n ∧
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)

/-- Bounded 2-adic exponent for unitary perfect numbers with at least five prime factors
carrying the exact odd-part and 2-adic balance divisibilities. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hc => ?_⟩
  obtain ⟨ha, hodd, heven⟩ := h1 n hn hc
  exact hA n hn hc ha hodd heven

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
