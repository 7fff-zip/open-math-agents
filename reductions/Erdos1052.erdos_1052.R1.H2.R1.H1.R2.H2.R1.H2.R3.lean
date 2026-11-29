import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3

open Finset
open scoped BigOperators
open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
    ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
    ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
        ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
      S.card ≤ K → z ∈ S →
      ∀ p ∈ S, p ≠ z → ∀ i : ℕ,
        (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                  q ∈ n.primeFactors ∧ q ∉ S) → i ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3
