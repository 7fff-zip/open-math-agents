import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

/-!
Both primes are at least 3, so the smaller one is 1, 3, 5, or 7 modulo 8.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R2

private theorem odd_prime_mod_eight {n : ℕ} (hp : n.Prime) (h2 : n % 2 = 1) :
    n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  omega

private theorem min_odd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) :
    (min p r).Prime ∧ (min p r) % 2 = 1 := by
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hr2 : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · omega
    · exact h
  rcases le_total p r with h | h
  · rw [min_eq_left h]; exact ⟨hp, hp2⟩
  · rw [min_eq_right h]; exact ⟨hr, hr2⟩

private theorem le_sum (a b c d : ℕ) :
    a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧
      c ≤ a + b + c + d ∧ d ≤ a + b + c + d := by
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → min p r % 8 = 1 → min p r ≤ B₃

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → min p r % 8 = 3 → min p r ≤ B₃

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → min p r % 8 = 5 → min p r ≤ B₃

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → min p r % 8 = 7 → min p r ≤ B₃

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨B1, k1⟩ := h1 c hc hpow
  obtain ⟨B2, k2⟩ := h2 c hc hpow
  obtain ⟨B3, k3⟩ := h3 c hc hpow
  obtain ⟨B4, k4⟩ := h4 c hc hpow
  refine ⟨B1 + B2 + B3 + B4, ?_⟩
  intro a S b u ha hScard hSsub hS hbal q hqS hqseed p r hp hr hpS hrS hne hex
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSsub hpS)).1
  have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hSsub hrS)).1
  obtain ⟨hminp, hmino⟩ := min_odd hp hr hp3 hr3
  have hs := le_sum B1 B2 B3 B4
  rcases odd_prime_mod_eight hminp hmino with h | h | h | h
  · exact (k1 a S ha hScard hSsub hS hbal q hqS hqseed p r hp hr hpS hrS hne hex h).trans hs.1
  · exact (k2 a S ha hScard hSsub hS hbal q hqS hqseed p r hp hr hpS hrS hne hex h).trans hs.2.1
  · exact (k3 a S ha hScard hSsub hS hbal q hqS hqseed p r hp hr hpS hrS hne hex h).trans hs.2.2.1
  · exact (k4 a S ha hScard hSsub hS hbal q hqS hqseed p r hp hr hpS hrS hne hex h).trans hs.2.2.2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R2
