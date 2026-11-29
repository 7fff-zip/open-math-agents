import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2
import Mathlib

/-!
# Two-adic valuation split for Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H3

Splits the large-prime product-overflow regime (every z in S satisfies 128 <= z
and S.card + 3 <= z, and the product exceeds 2101 / 2097) into the small
2-adic valuation regime (padicValNat 2 n <= 9) and the large 2-adic valuation
core (10 <= padicValNat 2 n).

- H1 (provable via Subbarao-Warren finiteness for bounded prime factor count):
  the odd part n / 2 ^ padicValNat 2 n is bounded when padicValNat 2 n <= 9.
- H2 (open core): the odd part is bounded when 10 <= padicValNat 2 n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2

def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    padicValNat 2 n ≤ 9 →
    n / 2 ^ padicValNat 2 n ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    10 ≤ padicValNat 2 n →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2.H3 := by
  rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro n hn hsq S hS hdom hprod
  by_cases h9 : padicValNat 2 n ≤ 9
  · exact le_trans (hM₁ n hn hsq S hS hdom hprod h9) (le_max_left M₁ M₂)
  · exact le_trans (hM₂ n hn hsq S hS hdom hprod (by omega)) (le_max_right M₁ M₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2
