import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3
import Mathlib

/-!
H1 bounds the number of positive divisors of a positive integer inside any
finite set by that integer. H2 retains the imprimitive seed-count bound
only for exponents at least 16. Main handles smaller exponents by H1:
all counted seeds divide 2^a+1, which is at most 2^15+1. Enlarging the
uniform bound by this fixed amount recovers every exponent. The large
exponent arithmetic count remains an independent open hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 0 < n → (∀ p ∈ S, 0 < p) →
    (S.filter (fun p => p ∣ n)).card ≤ n

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 16 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.H2 := by
  intro finiteDivisors core c hc hpower
  obtain ⟨K, hK⟩ := core c hc hpower
  refine ⟨max K (2 ^ 15 + 1), ?_⟩
  intro a S b u ha hsize hinter support balance reaches
  by_cases hlarge : 16 ≤ a
  · exact (hK a S ha hlarge hsize hinter support balance).trans (le_max_left K _)
  · have hdiv := finiteDivisors (2 ^ a + 1) S (by positivity)
        (fun p hp => (support p hp).1.pos)
    have hsub : S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r) ⊆
        S.filter (fun r => r ∣ 2 ^ a + 1) := by
      intro r hr
      have h := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
    have ha15 : a ≤ 15 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ha15
    have hbound : 2 ^ a + 1 ≤ 2 ^ 15 + 1 := by omega
    exact ((Finset.card_le_card hsub).trans hdiv).trans
      (hbound.trans (le_max_right K (2 ^ 15 + 1)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2
