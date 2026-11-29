import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧
        (∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) ∧
        ((1+r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t%3 = 1 ∧ Odd ((1+t).factorization 2) ∧
          (1+t = 2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1+t).factorization d = 1)) ∧
        (∀ t ∈ S, reaches r t → ((1+t).primeFactors.erase 2).card ≤ 1))).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1.H1 := by
  intro hinv hcore c hcodd hc2
  obtain ⟨L, hcore⟩ := hcore c hcodd hc2
  refine ⟨L, ?_⟩
  intro a S b u ha hx1 hx2 hS heq
  exact hcore a S ha hx1 hx2 hS heq (hinv c a S hcodd ha hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3
