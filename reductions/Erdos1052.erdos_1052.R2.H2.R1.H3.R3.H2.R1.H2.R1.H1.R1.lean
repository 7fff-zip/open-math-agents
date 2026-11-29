import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1
import Mathlib

/-!
# Mersenne Prime versus Odd-Cofactor Split for Cunningham-Chain Non-Core Primes

Splits the r mod 4 = 1 Cunningham-chain branch into:
1. H1: Mersenne exponent primality and odd-cofactor prime extraction for any prime p with
   2 <= (1 + p).factorization 2: either 1 + p = 2 ^ k with k prime, or 1 + p is divisible by
   t * 2 ^ k for some odd prime t.
2. H2: Mersenne prime branch where 1 + p = 2 ^ k and k is prime.
3. H3: Odd-cofactor branch where some odd prime t in c.primeFactors union S satisfies
   t < p, t * 2 ^ k divides 1 + p, and 4 * t <= 1 + p.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1

/-- Every prime p with 2-adic valuation at least 2 on 1 + p is either a Mersenne prime with prime
exponent or has an odd prime cofactor dividing (1 + p) / 2 ^ v2(1 + p). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ≤ (1 + p).factorization 2 →
    (1 + p = 2 ^ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime) ∨
    (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t * 2 ^ (1 + p).factorization 2 ∣ 1 + p)

/-- Mersenne prime branch: 1 + p is a pure power of 2 with prime exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2a₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        1 + p = 2 ^ (1 + p).factorization 2 →
        ((1 + p).factorization 2).Prime →
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
          (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        (1 + p).factorization 2 ≤ V2a₁

/-- Odd-cofactor branch: 1 + p admits an odd prime cofactor t in c.primeFactors union S with t < p. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2a₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (∃ t ∈ c.primeFactors ∪ S, t < p ∧
          t * 2 ^ (1 + p).factorization 2 ∣ 1 + p ∧ 4 * t ≤ 1 + p) →
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
          (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        (1 + p).factorization 2 ≤ V2a₂

/-- Combines Mersenne exponent primality with the Mersenne and odd-cofactor valuation bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2a₁, hV2a₁⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2a₂, hV2a₂⟩ := h3 c hc_odd hc_pow hc_card hc225
  refine ⟨max V2a₁ V2a₂, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2 hbud hr
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  obtain ⟨hpp, _⟩ := hSprime p hp
  rcases h1 p hpp hp_v2 with ⟨hmers, hkprime⟩ | ⟨t, ht_prime, ht_ne2, ht_dvd⟩
  · exact (hV2a₁ a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2 hmers hkprime hbud hr).trans
      (le_max_left _ _)
  · have ht_dvd_1p : t ∣ 1 + p := dvd_trans (dvd_mul_right t _) ht_dvd
    have h1p_dvd_prod : 1 + p ∣ ∏ s ∈ S, (1 + s) := Finset.dvd_prod_of_mem (fun s => 1 + s) hp
    have ht_dvd_rhs : t ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
      rw [← heq]
      exact dvd_mul_of_dvd_right (dvd_trans ht_dvd_1p h1p_dvd_prod) _
    have ht_mem : t ∈ c.primeFactors ∪ S := by
      rcases ht_prime.prime.dvd_mul.mp ht_dvd_rhs with ht_2b | ht_prodS
      · refine Finset.mem_union_left _ ?_
        rcases ht_prime.prime.dvd_mul.mp ht_2b with ht_2 | ht_b
        · exfalso
          exact ht_ne2 (((Nat.dvd_prime Nat.prime_two).mp ht_2).resolve_left ht_prime.ne_one)
        · rcases ht_prime.prime.dvd_mul.mp ht_b with ht_2a | ht_c
          · exfalso
            have ht_2 : t ∣ 2 := ht_prime.dvd_of_dvd_pow ht_2a
            exact ht_ne2 (((Nat.dvd_prime Nat.prime_two).mp ht_2).resolve_left ht_prime.ne_one)
          · exact Nat.mem_primeFactors.mpr ⟨ht_prime, ht_c, hc_ne0⟩
      · refine Finset.mem_union_right _ ?_
        obtain ⟨s, hsS, ht_dvd_s⟩ := (ht_prime.prime.dvd_finsetProd_iff (fun s => s)).mp ht_prodS
        have hsp : s.Prime := (hSprime s hsS).1
        have hts : t = s := ((Nat.dvd_prime hsp).mp ht_dvd_s).resolve_left ht_prime.ne_one
        exact hts ▸ hsS
    have h4_le_pow : 4 ≤ 2 ^ (1 + p).factorization 2 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (1 + p).factorization 2 := Nat.pow_le_pow_right (by decide) hp_v2
    have hmul_le : t * 2 ^ (1 + p).factorization 2 ≤ 1 + p :=
      Nat.le_of_dvd (by positivity) ht_dvd
    have h4t_le : 4 * t ≤ 1 + p := by nlinarith
    have ht_lt_p : t < p := by
      have := ht_prime.two_le
      omega
    exact (hV2a₂ a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2
      ⟨t, ht_mem, ht_lt_p, ht_dvd, h4t_le⟩ hbud hr).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1
