import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# 3-Adic Carry Decomposition for Odd Exponents in Unitary Perfect Numbers

For a unitary perfect number n with odd 2-adic valuation a = v2(n) divisible by 3
and at least four simple odd prime factors, write k = v3(a) >= 1. The cyclotomic
factor 2^(3^k) + 1 divides 2^a + 1 and hence n, forcing v3(n) >= k + 1 >= 2
so that 3 is a repeated prime factor and a >= 9. Expanding the 3-adic valuation of
the unitary divisor sum product equal to 2n yields the exact carry equation

  v3(n) = k + 1 + sum over odd primes p != 3 dividing n of v3(p^e + 1).

This splits the remaining bound on k into two disjoint arithmetic regimes:
1. H1 (unconditional structural theorem): proves a >= 9, 2^(3^k) + 1 | n, and
   the exact 3-adic carry sum identity.
2. H2 (zero external 3-adic carry): v3(n) = k + 1, forcing every simple odd prime
   factor p of n to satisfy p = 1 (mod 3).
3. H3 (positive external 3-adic carry): v3(n) >= k + 2, witnessed by a prime factor
   p of n with p = 2 (mod 3) and odd exponent in n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2

open scoped BigOperators

/-- Unconditional 3-adic carry equation, cyclotomic divisibility, and lower bound a >= 9
for odd exponents a = v2(n) divisible by 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd (n.factorization 2) → 1 ≤ (n.factorization 2).factorization 3 →
    9 ≤ n.factorization 2 ∧
    2 ^ (3 ^ (n.factorization 2).factorization 3) + 1 ∣ n ∧
    n.factorization 3 = (n.factorization 2).factorization 3 + 1 +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3),
        (p ^ n.factorization p + 1).factorization 3

/-- Zero external 3-adic carry regime: v3(n) = k + 1 and every simple odd prime factor
satisfies p % 3 = 1. -/
def H2 : Prop :=
  ∃ E₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd (n.factorization 2) → 9 ≤ n.factorization 2 →
    2 ^ (3 ^ (n.factorization 2).factorization 3) + 1 ∣ n →
    n.factorization 3 = (n.factorization 2).factorization 3 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (n.factorization 2).factorization 3 ≤ E₁

/-- Positive external 3-adic carry regime: v3(n) >= k + 2, witnessed by a prime factor
p = 2 (mod 3) occurring to an odd exponent. -/
def H3 : Prop :=
  ∃ E₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Odd (n.factorization 2) → 9 ≤ n.factorization 2 →
    2 ^ (3 ^ (n.factorization 2).factorization 3) + 1 ∣ n →
    (n.factorization 2).factorization 3 + 2 ≤ n.factorization 3 →
    (∃ p ∈ n.primeFactors, p % 3 = 2 ∧ Odd (n.factorization p)) →
    (n.factorization 2).factorization 3 ≤ E₂

lemma prime_mod_three_eq_one_of_not_dvd {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hnd : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have h2 : p % 3 ≠ 2 := by
    intro h
    apply hnd
    omega
  omega

lemma mod_three_and_odd_of_three_dvd_pow_add_one {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 3 ∣ p ^ e + 1) : p % 3 = 2 ∧ Odd e := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3).symm
  have hrem : (p ^ e + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hpow : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hpmod with h1 | h2
  · rw [h1, one_pow] at hpow
    omega
  · refine ⟨h2, ?_⟩
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ho
    · have hsq : (p * p) % 3 = 1 := by
        rw [Nat.mul_mod, h2]
      have hpe : p ^ (m + m) % 3 = 1 := by
        rw [pow_add, ← mul_pow, Nat.pow_mod, hsq, one_pow]
        rfl
      omega
    · exact ho

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3
  rcases h2 with ⟨E₁, hE₁⟩
  rcases h3 with ⟨E₂, hE₂⟩
  refine ⟨max E₁ E₂, fun n hn hcard hodd => ?_⟩
  set a := n.factorization 2
  set k := a.factorization 3
  by_cases hk0 : k = 0
  · simp [k, hk0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨ha9, hcyc, hsum⟩ := h1 n hn hcard hodd hk1
    set S3 := ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3),
      (p ^ n.factorization p + 1).factorization 3
    by_cases hS3 : S3 = 0
    · have h3eq : n.factorization 3 = k + 1 := by
        simpa [a, k, S3, hS3] using hsum
      have hall : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 := by
        intro p hpn hp2 hfp1
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
        have hp3 : p ≠ 3 := by
          intro h
          subst h
          omega
        have hmem : p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 3) :=
          Finset.mem_filter.mpr ⟨hpn, hp2, hp3⟩
        have hzero : (p ^ n.factorization p + 1).factorization 3 = 0 :=
          (Finset.sum_eq_zero_iff.mp hS3) p hmem
        have hnd : ¬ 3 ∣ p + 1 := by
          intro hd
          have hpos : 1 ≤ (p + 1).factorization 3 :=
            (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mp hd
          rw [hfp1, pow_one] at hzero
          omega
        exact prime_mod_three_eq_one_of_not_dvd hp hp3 hnd
      exact le_trans (hE₁ n hn hcard hodd ha9 hcyc h3eq hall) (le_max_left E₁ E₂)
    · have h3ge : k + 2 ≤ n.factorization 3 := by
        have hpos : 1 ≤ S3 := Nat.pos_of_ne_zero hS3
        have hsum' : n.factorization 3 = k + 1 + S3 := by simpa [a, k, S3] using hsum
        omega
      obtain ⟨p, hmem, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS3
      obtain ⟨hpn, hp2, hp3⟩ := Finset.mem_filter.mp hmem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hd : 3 ∣ p ^ n.factorization p + 1 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mpr
          (Nat.pos_of_ne_zero hpne)
      obtain ⟨hmod2, hodd_e⟩ := mod_three_and_odd_of_three_dvd_pow_add_one hp hp3 hd
      exact le_trans (hE₂ n hn hcard hodd ha9 hcyc h3ge ⟨p, hpn, hmod2, hodd_e⟩) (le_max_right E₁ E₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2
