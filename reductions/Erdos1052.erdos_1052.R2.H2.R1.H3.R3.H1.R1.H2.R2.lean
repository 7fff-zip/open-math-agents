import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1

/-!
# Unitary-abundant vs unitary-deficient core split for multi-prime odd powerful cores

For a multi-prime odd powerful core c, let P be the unitary divisor sum of c.
Since both 1 + 2^a > 2^a and prod (1 + p) > prod p hold strictly on nonempty S,
any core with 2c <= P forces LHS > 2b prod p, making the balance equation impossible.
Thus bounding Cunningham-chain primes in S reduces to the unitary-deficient core regime P < 2c.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    2 * c ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      False

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc225
  by_cases hcore : 2 * c ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  · refine ⟨0, fun a S ha5 hS4 hSsub hSprime heq hbal => ?_⟩
    exact False.elim (h1 c hc_odd hc_pow hc_card hc225 hcore a S ha5 hS4 hSsub hSprime heq hbal)
  · exact h2 c hc_odd hc_pow hc_card hc225 (lt_of_not_ge hcore)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2
