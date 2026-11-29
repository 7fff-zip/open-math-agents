import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2

/-!
A prime that is 3 mod 4 is either 3 or 7 mod 8.
The first residue forces the 2-valuation of one plus the prime to be exactly 2.
The second leaves it at least 3. Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H3_R1

private theorem mod8_of_mod4 {n : ℕ} (h : n % 4 = 3) : n % 8 = 3 ∨ n % 8 = 7 := by
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  have h4 : 4 ∣ 8 := by decide
  have hmod : (n % 8) % 4 = 3 := by
    rw [Nat.mod_mod_of_dvd n h4, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, ∃ t ∈ S, p < r ∧ r < t ∧ 2 * p ∣ r + 1 ∧ 2 * r ∣ t + 1) →
        p % 8 = 3 → (1 + p).factorization 2 ≤ V3
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, ∃ t ∈ S, p < r ∧ r < t ∧ 2 * p ∣ r + 1 ∧ 2 * r ∣ t + 1) →
        p % 8 = 7 → (1 + p).factorization 2 ≤ V3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H3 := by
  intro h1 h2 c hc hpow hcard h225
  obtain ⟨V1, k1⟩ := h1 c hc hpow hcard h225
  obtain ⟨V2, k2⟩ := h2 c hc hpow hcard h225
  refine ⟨V1 + V2, ?_⟩
  intro a S b u ha hcardS hsub hprime heq hledger p hp hp4 hfac hex
  have hs := le_sum V1 V2
  rcases mod8_of_mod4 hp4 with h | h
  · exact (k1 a S ha hcardS hsub hprime heq hledger p hp hp4 hfac hex h).trans hs.1
  · exact (k2 a S ha hcardS hsub hprime heq hledger p hp hp4 hfac hex h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H3_R1
