import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

-- Credit: @luigir86
-- Uses: #310051
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R2

open scoped BigOperators

/-- Long chains force arbitrarily many bounded primes off the chain. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ K : ℕ, 1 ≤ K → ∃ B N : ℕ, ∀ L : ℕ, N ≤ L →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) → K ≤ ((S.filter (fun p => p ≤ B)) \ ((Finset.range (L + 1)).image f)).card

/-- For some fixed multiplicity, bounded off-chain primes obstruct long chains. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ, ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) → K ≤ ((S.filter (fun p => p ≤ B)) \ ((Finset.range (L + 1)).image f)).card → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H2 := by
  intro h₁ h₂ c hc hpow
  obtain ⟨K, hK, hbound⟩ := h₂ c hc hpow
  obtain ⟨B, N, hlarge⟩ := h₁ c hc hpow K hK
  obtain ⟨M, hsmall⟩ := hbound B
  refine ⟨max N M, fun a S ha hs hsub hp hbal f hf hstep hdec hmono => ?_⟩
  exact hsmall (max N M) (Nat.le_max_right N M) a S ha hs hsub hp hbal f hf hstep hdec hmono
    (hlarge (max N M) (Nat.le_max_left N M) a S ha hs hsub hp hbal f hf hstep hdec hmono)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R2
