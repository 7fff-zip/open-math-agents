import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2
import Mathlib

/-!
# Prime-factor cardinality split for Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H2

Splits the dense large-support non-simple prime regime (all z in S satisfy 128 <= z,
126 <= S.card, and some z in S satisfies z < S.card + 3) by total distinct prime
factor count n.primeFactors.card.

- H1 (provable via Subbarao-Warren finiteness for bounded prime factor count):
  the odd part n / 2 ^ padicValNat 2 n is bounded when n.primeFactors.card <= 200.
- H2 (open core): the odd part is bounded when 201 <= n.primeFactors.card.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2

def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 126 ≤ S.card → (∃ z ∈ S, z < S.card + 3) →
    n.primeFactors.card ≤ 200 →
    n / 2 ^ padicValNat 2 n ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 126 ≤ S.card → (∃ z ∈ S, z < S.card + 3) →
    201 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2.H2 := by
  rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro n hn hsq S hS h128 hcard hz
  by_cases hk : n.primeFactors.card ≤ 200
  · exact le_trans (hM₁ n hn hsq S hS h128 hcard hz hk) (le_max_left M₁ M₂)
  · exact le_trans (hM₂ n hn hsq S hS h128 hcard hz (by omega)) (le_max_right M₁ M₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H2_R2
