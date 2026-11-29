import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

/-!
Complementary four-way 2-adic reduction of the fourth-Fermat-prime exponent
`n.factorization 65537` for step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1.

Proves unconditionally:
1. Exact 65537-valuation balance: `v_65537(a) + 1 <= n.factorization 65537`, and whenever
   `v_65537(a)` is even, `v_65537(a) + 2 <= n.factorization 65537` together with an odd-valuation
   odd prime donor `q != 65537` for `65537`.
2. Binary cyclotomic forcing: `3 | a -> 193 | n` and `22253377 | n`;
   `5 | a -> 414721 | n` and `44479210368001 | n`.
3. Exact 2-adic companion forcing for every `t >= 1` with `n.factorization 65537 = 2^t * u` (`u` odd):
   `65537^(2^t) = 1 + 2^(16+t)*(2*w+1)` forces an odd prime divisor `q` of `65537^(2^t)+1` in `n`
   with `2^(t+1) | q - 1` and `not 2^(t+16) | q - 1`.
4. Splits `n.factorization 65537` into four exhaustive 2-adic branches (`% 4 = 2`, `% 8 = 4`,
   `% 16 = 8`, `16 | e`), certifying all forced primes in `S` and `n`, excluding `5, 17, 257` from
   `2^a + 1`, and deriving unconditional `S.card` lower bounds (`j + 3 <= S.card` and seed-amplified
   `k + 3 <= S.card`) without requiring `S.card <= 900`.
-/

-- Credit: @OjusSinghal

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
  (dvd_n_of_dvd_two_pow_add_one mem_S_of_mod3_two)
open Erdos1052FermatFour (fermat_four_prime)
open Erdos1052FermatFourSource (odd_cofactor_of_seed_exponent)

-- Section 1. The four 2-adic branches for n.factorization 65537.

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ n.factorization 65537 →
    (Even (padicValNat 65537 (padicValNat 2 n)) →
      padicValNat 65537 (padicValNat 2 n) + 2 ≤ n.factorization 65537 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ Odd (padicValNat 65537 (1 + q ^ n.factorization q))) →
    (3 ∣ padicValNat 2 n → 193 ∣ n ∧ 22253377 ∣ n) →
    (5 ∣ padicValNat 2 n → 414721 ∣ n ∧ 44479210368001 ∣ n) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S → 8681 ∈ S → 49477 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card) →
    (∀ k, 5 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    (∀ k, 8681 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ n.factorization 65537 →
    (Even (padicValNat 65537 (padicValNat 2 n)) →
      padicValNat 65537 (padicValNat 2 n) + 2 ≤ n.factorization 65537 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ Odd (padicValNat 65537 (1 + q ^ n.factorization q))) →
    (3 ∣ padicValNat 2 n → 193 ∣ n ∧ 22253377 ∣ n) →
    (5 ∣ padicValNat 2 n → 414721 ∣ n ∧ 44479210368001 ∣ n) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S → 542584411746660593 ∈ S → ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card) →
    (∀ k, 17 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    (∀ k, 542584411746660593 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ n.factorization 65537 →
    (Even (padicValNat 65537 (padicValNat 2 n)) →
      padicValNat 65537 (padicValNat 2 n) + 2 ≤ n.factorization 65537 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ Odd (padicValNat 65537 (1 + q ^ n.factorization q))) →
    (3 ∣ padicValNat 2 n → 193 ∣ n ∧ 22253377 ∣ n) →
    (5 ∣ padicValNat 2 n → 414721 ∣ n ∧ 44479210368001 ∣ n) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S → 311537 ∈ S → 70569649 ∣ n → 73870129 ∣ n → 407692659264049 ∣ n →
    ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card) →
    (∀ k, 257 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    (∀ k, 311537 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ n.factorization 65537 →
    (Even (padicValNat 65537 (padicValNat 2 n)) →
      padicValNat 65537 (padicValNat 2 n) + 2 ≤ n.factorization 65537 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ Odd (padicValNat 65537 (1 + q ^ n.factorization q))) →
    (3 ∣ padicValNat 2 n → 193 ∣ n ∧ 22253377 ∣ n) →
    (5 ∣ padicValNat 2 n → 414721 ∣ n ∧ 44479210368001 ∣ n) →
    16 ∣ n.factorization 65537 →
    (∀ t u, 4 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ q ∣ 65537 ^ (2 ^ t) + 1 ∧
        2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 16) ∣ q - 1) →
    (n.factorization 65537 % 32 = 16 →
      4365089 ∈ S ∧
      (∃ q ∈ S, q ≠ 65537 ∧ q ≠ 4365089 ∧ q ∣ 65537 ^ 16 + 1 ∧ 32 ∣ q - 1) ∧
      (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 2 ≤ S.card) ∧
      (∀ k, 4365089 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card)) →
    padicValNat 2 n ≤ A

-- Section 2. Lucas primality certificates.

lemma lucas_ne_one {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)


theorem lprime_8681 : Nat.Prime 8681 := by
  refine lucas_primality 8681 (15 : ZMod 8681) ?_ (fun q hq hd => ?_)
  · rw [show 8681 - 1 = 8680 from by norm_num]
    reduce_mod_char
  · have e : 8681 - 1 = [2 ^ 3, 5 ^ 1, 7 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8681 - 1) / 2 = 4340 from by norm_num]
      exact lucas_ne_one (r := 8680) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8681 - 1) / 5 = 1736 from by norm_num]
      exact lucas_ne_one (r := 5966) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8681 - 1) / 7 = 1240 from by norm_num]
      exact lucas_ne_one (r := 4067) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8681 - 1) / 31 = 280 from by norm_num]
      exact lucas_ne_one (r := 4096) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_49477 : Nat.Prime 49477 := by
  refine lucas_primality 49477 (11 : ZMod 49477) ?_ (fun q hq hd => ?_)
  · rw [show 49477 - 1 = 49476 from by norm_num]
    reduce_mod_char
  · have e : 49477 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 19 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49477 - 1) / 2 = 24738 from by norm_num]
      exact lucas_ne_one (r := 49476) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49477 - 1) / 3 = 16492 from by norm_num]
      exact lucas_ne_one (r := 32788) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49477 - 1) / 7 = 7068 from by norm_num]
      exact lucas_ne_one (r := 43494) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49477 - 1) / 19 = 2604 from by norm_num]
      exact lucas_ne_one (r := 12250) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49477 - 1) / 31 = 1596 from by norm_num]
      exact lucas_ne_one (r := 30327) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_70621 : Nat.Prime 70621 := by
  refine lucas_primality 70621 (6 : ZMod 70621) ?_ (fun q hq hd => ?_)
  · rw [show 70621 - 1 = 70620 from by norm_num]
    reduce_mod_char
  · have e : 70621 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 11 ^ 1, 107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70621 - 1) / 2 = 35310 from by norm_num]
      exact lucas_ne_one (r := 70620) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70621 - 1) / 3 = 23540 from by norm_num]
      exact lucas_ne_one (r := 33699) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70621 - 1) / 5 = 14124 from by norm_num]
      exact lucas_ne_one (r := 27926) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70621 - 1) / 11 = 6420 from by norm_num]
      exact lucas_ne_one (r := 16161) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70621 - 1) / 107 = 660 from by norm_num]
      exact lucas_ne_one (r := 56908) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_30341 : Nat.Prime 30341 := by
  refine lucas_primality 30341 (2 : ZMod 30341) ?_ (fun q hq hd => ?_)
  · rw [show 30341 - 1 = 30340 from by norm_num]
    reduce_mod_char
  · have e : 30341 - 1 = [2 ^ 2, 5 ^ 1, 37 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30341 - 1) / 2 = 15170 from by norm_num]
      exact lucas_ne_one (r := 30340) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30341 - 1) / 5 = 6068 from by norm_num]
      exact lucas_ne_one (r := 8792) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30341 - 1) / 37 = 820 from by norm_num]
      exact lucas_ne_one (r := 8589) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30341 - 1) / 41 = 740 from by norm_num]
      exact lucas_ne_one (r := 20008) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1274323 : Nat.Prime 1274323 := by
  refine lucas_primality 1274323 (2 : ZMod 1274323) ?_ (fun q hq hd => ?_)
  · rw [show 1274323 - 1 = 1274322 from by norm_num]
    reduce_mod_char
  · have e : 1274323 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 30341 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1274323 - 1) / 2 = 637161 from by norm_num]
      exact lucas_ne_one (r := 1274322) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1274323 - 1) / 3 = 424774 from by norm_num]
      exact lucas_ne_one (r := 1119710) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1274323 - 1) / 7 = 182046 from by norm_num]
      exact lucas_ne_one (r := 412626) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_30341).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1274323 - 1) / 30341 = 42 from by norm_num]
      exact lucas_ne_one (r := 1027664) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_149389981207781 : Nat.Prime 149389981207781 := by
  refine lucas_primality 149389981207781 (10 : ZMod 149389981207781) ?_ (fun q hq hd => ?_)
  · rw [show 149389981207781 - 1 = 149389981207780 from by norm_num]
    reduce_mod_char
  · have e : 149389981207781 - 1 = [2 ^ 2, 5 ^ 1, 83 ^ 1, 70621 ^ 1, 1274323 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149389981207781 - 1) / 2 = 74694990603890 from by norm_num]
      exact lucas_ne_one (r := 149389981207780) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149389981207781 - 1) / 5 = 29877996241556 from by norm_num]
      exact lucas_ne_one (r := 30382433952015) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149389981207781 - 1) / 83 = 1799879291660 from by norm_num]
      exact lucas_ne_one (r := 69949430125902) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_70621).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149389981207781 - 1) / 70621 = 2115376180 from by norm_num]
      exact lucas_ne_one (r := 32793134675863) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_1274323).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149389981207781 - 1) / 1274323 = 117230860 from by norm_num]
      exact lucas_ne_one (r := 94317215322478) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_542584411746660593 : Nat.Prime 542584411746660593 := by
  refine lucas_primality 542584411746660593 (3 : ZMod 542584411746660593) ?_ (fun q hq hd => ?_)
  · rw [show 542584411746660593 - 1 = 542584411746660592 from by norm_num]
    reduce_mod_char
  · have e : 542584411746660593 - 1 = [2 ^ 4, 227 ^ 1, 149389981207781 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (542584411746660593 - 1) / 2 = 271292205873330296 from by norm_num]
      exact lucas_ne_one (r := 542584411746660592) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (542584411746660593 - 1) / 227 = 2390239699324496 from by norm_num]
      exact lucas_ne_one (r := 509894328198784348) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_149389981207781).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (542584411746660593 - 1) / 149389981207781 = 3632 from by norm_num]
      exact lucas_ne_one (r := 288926420626970083) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_19471 : Nat.Prime 19471 := by
  refine lucas_primality 19471 (11 : ZMod 19471) ?_ (fun q hq hd => ?_)
  · rw [show 19471 - 1 = 19470 from by norm_num]
    reduce_mod_char
  · have e : 19471 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 11 ^ 1, 59 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19471 - 1) / 2 = 9735 from by norm_num]
      exact lucas_ne_one (r := 19470) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19471 - 1) / 3 = 6490 from by norm_num]
      exact lucas_ne_one (r := 10642) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19471 - 1) / 5 = 3894 from by norm_num]
      exact lucas_ne_one (r := 4117) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19471 - 1) / 11 = 1770 from by norm_num]
      exact lucas_ne_one (r := 12303) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19471 - 1) / 59 = 330 from by norm_num]
      exact lucas_ne_one (r := 1442) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_311537 : Nat.Prime 311537 := by
  refine lucas_primality 311537 (3 : ZMod 311537) ?_ (fun q hq hd => ?_)
  · rw [show 311537 - 1 = 311536 from by norm_num]
    reduce_mod_char
  · have e : 311537 - 1 = [2 ^ 4, 19471 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (311537 - 1) / 2 = 155768 from by norm_num]
      exact lucas_ne_one (r := 311536) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_19471).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (311537 - 1) / 19471 = 16 from by norm_num]
      exact lucas_ne_one (r := 54615) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_25793 : Nat.Prime 25793 := by
  refine lucas_primality 25793 (3 : ZMod 25793) ?_ (fun q hq hd => ?_)
  · rw [show 25793 - 1 = 25792 from by norm_num]
    reduce_mod_char
  · have e : 25793 - 1 = [2 ^ 6, 13 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25793 - 1) / 2 = 12896 from by norm_num]
      exact lucas_ne_one (r := 25792) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25793 - 1) / 13 = 1984 from by norm_num]
      exact lucas_ne_one (r := 4847) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25793 - 1) / 31 = 832 from by norm_num]
      exact lucas_ne_one (r := 14721) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_70569649 : Nat.Prime 70569649 := by
  refine lucas_primality 70569649 (7 : ZMod 70569649) ?_ (fun q hq hd => ?_)
  · rw [show 70569649 - 1 = 70569648 from by norm_num]
    reduce_mod_char
  · have e : 70569649 - 1 = [2 ^ 4, 3 ^ 2, 19 ^ 1, 25793 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70569649 - 1) / 2 = 35284824 from by norm_num]
      exact lucas_ne_one (r := 70569648) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70569649 - 1) / 3 = 23523216 from by norm_num]
      exact lucas_ne_one (r := 1814543) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70569649 - 1) / 19 = 3714192 from by norm_num]
      exact lucas_ne_one (r := 18094210) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_25793).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (70569649 - 1) / 25793 = 2736 from by norm_num]
      exact lucas_ne_one (r := 28937491) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1613 : Nat.Prime 1613 := by
  refine lucas_primality 1613 (3 : ZMod 1613) ?_ (fun q hq hd => ?_)
  · rw [show 1613 - 1 = 1612 from by norm_num]
    reduce_mod_char
  · have e : 1613 - 1 = [2 ^ 2, 13 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1613 - 1) / 2 = 806 from by norm_num]
      exact lucas_ne_one (r := 1612) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1613 - 1) / 13 = 124 from by norm_num]
      exact lucas_ne_one (r := 775) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1613 - 1) / 31 = 52 from by norm_num]
      exact lucas_ne_one (r := 918) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_9679 : Nat.Prime 9679 := by
  refine lucas_primality 9679 (3 : ZMod 9679) ?_ (fun q hq hd => ?_)
  · rw [show 9679 - 1 = 9678 from by norm_num]
    reduce_mod_char
  · have e : 9679 - 1 = [2 ^ 1, 3 ^ 1, 1613 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9679 - 1) / 2 = 4839 from by norm_num]
      exact lucas_ne_one (r := 9678) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9679 - 1) / 3 = 3226 from by norm_num]
      exact lucas_ne_one (r := 2913) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_1613).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9679 - 1) / 1613 = 6 from by norm_num]
      exact lucas_ne_one (r := 729) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_73870129 : Nat.Prime 73870129 := by
  refine lucas_primality 73870129 (17 : ZMod 73870129) ?_ (fun q hq hd => ?_)
  · rw [show 73870129 - 1 = 73870128 from by norm_num]
    reduce_mod_char
  · have e : 73870129 - 1 = [2 ^ 4, 3 ^ 2, 53 ^ 1, 9679 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (73870129 - 1) / 2 = 36935064 from by norm_num]
      exact lucas_ne_one (r := 73870128) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (73870129 - 1) / 3 = 24623376 from by norm_num]
      exact lucas_ne_one (r := 7021498) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (73870129 - 1) / 53 = 1393776 from by norm_num]
      exact lucas_ne_one (r := 34914789) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_9679).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (73870129 - 1) / 9679 = 7632 from by norm_num]
      exact lucas_ne_one (r := 52932844) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1151 : Nat.Prime 1151 := by
  refine lucas_primality 1151 (17 : ZMod 1151) ?_ (fun q hq hd => ?_)
  · rw [show 1151 - 1 = 1150 from by norm_num]
    reduce_mod_char
  · have e : 1151 - 1 = [2 ^ 1, 5 ^ 2, 23 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1151 - 1) / 2 = 575 from by norm_num]
      exact lucas_ne_one (r := 1150) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1151 - 1) / 5 = 230 from by norm_num]
      exact lucas_ne_one (r := 224) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1151 - 1) / 23 = 50 from by norm_num]
      exact lucas_ne_one (r := 937) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_199113793 : Nat.Prime 199113793 := by
  refine lucas_primality 199113793 (5 : ZMod 199113793) ?_ (fun q hq hd => ?_)
  · rw [show 199113793 - 1 = 199113792 from by norm_num]
    reduce_mod_char
  · have e : 199113793 - 1 = [2 ^ 6, 3 ^ 1, 17 ^ 1, 53 ^ 1, 1151 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (199113793 - 1) / 2 = 99556896 from by norm_num]
      exact lucas_ne_one (r := 199113792) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (199113793 - 1) / 3 = 66371264 from by norm_num]
      exact lucas_ne_one (r := 197935987) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (199113793 - 1) / 17 = 11712576 from by norm_num]
      exact lucas_ne_one (r := 71562953) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (199113793 - 1) / 53 = 3756864 from by norm_num]
      exact lucas_ne_one (r := 126712945) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_1151).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (199113793 - 1) / 1151 = 172992 from by norm_num]
      exact lucas_ne_one (r := 161192548) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_407692659264049 : Nat.Prime 407692659264049 := by
  refine lucas_primality 407692659264049 (7 : ZMod 407692659264049) ?_ (fun q hq hd => ?_)
  · rw [show 407692659264049 - 1 = 407692659264048 from by norm_num]
    reduce_mod_char
  · have e : 407692659264049 - 1 = [2 ^ 4, 3 ^ 2, 59 ^ 1, 241 ^ 1, 199113793 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (407692659264049 - 1) / 2 = 203846329632024 from by norm_num]
      exact lucas_ne_one (r := 407692659264048) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (407692659264049 - 1) / 3 = 135897553088016 from by norm_num]
      exact lucas_ne_one (r := 353313798366373) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (407692659264049 - 1) / 59 = 6910045072272 from by norm_num]
      exact lucas_ne_one (r := 168558228433091) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (407692659264049 - 1) / 241 = 1691670785328 from by norm_num]
      exact lucas_ne_one (r := 338190030953633) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_199113793).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (407692659264049 - 1) / 199113793 = 2047536 from by norm_num]
      exact lucas_ne_one (r := 39499355026868) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1499 : Nat.Prime 1499 := by
  refine lucas_primality 1499 (2 : ZMod 1499) ?_ (fun q hq hd => ?_)
  · rw [show 1499 - 1 = 1498 from by norm_num]
    reduce_mod_char
  · have e : 1499 - 1 = [2 ^ 1, 7 ^ 1, 107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1499 - 1) / 2 = 749 from by norm_num]
      exact lucas_ne_one (r := 1498) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1499 - 1) / 7 = 214 from by norm_num]
      exact lucas_ne_one (r := 1247) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1499 - 1) / 107 = 14 from by norm_num]
      exact lucas_ne_one (r := 1394) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_4365089 : Nat.Prime 4365089 := by
  refine lucas_primality 4365089 (12 : ZMod 4365089) ?_ (fun q hq hd => ?_)
  · rw [show 4365089 - 1 = 4365088 from by norm_num]
    reduce_mod_char
  · have e : 4365089 - 1 = [2 ^ 5, 7 ^ 1, 13 ^ 1, 1499 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4365089 - 1) / 2 = 2182544 from by norm_num]
      exact lucas_ne_one (r := 4365088) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4365089 - 1) / 7 = 623584 from by norm_num]
      exact lucas_ne_one (r := 3245190) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4365089 - 1) / 13 = 335776 from by norm_num]
      exact lucas_ne_one (r := 3424054) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_1499).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4365089 - 1) / 1499 = 2912 from by norm_num]
      exact lucas_ne_one (r := 1846338) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_115903 : Nat.Prime 115903 := by
  refine lucas_primality 115903 (3 : ZMod 115903) ?_ (fun q hq hd => ?_)
  · rw [show 115903 - 1 = 115902 from by norm_num]
    reduce_mod_char
  · have e : 115903 - 1 = [2 ^ 1, 3 ^ 2, 47 ^ 1, 137 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (115903 - 1) / 2 = 57951 from by norm_num]
      exact lucas_ne_one (r := 115902) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (115903 - 1) / 3 = 38634 from by norm_num]
      exact lucas_ne_one (r := 89490) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (115903 - 1) / 47 = 2466 from by norm_num]
      exact lucas_ne_one (r := 96343) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (115903 - 1) / 137 = 846 from by norm_num]
      exact lucas_ne_one (r := 26431) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_22253377 : Nat.Prime 22253377 := by
  refine lucas_primality 22253377 (5 : ZMod 22253377) ?_ (fun q hq hd => ?_)
  · rw [show 22253377 - 1 = 22253376 from by norm_num]
    reduce_mod_char
  · have e : 22253377 - 1 = [2 ^ 6, 3 ^ 1, 115903 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22253377 - 1) / 2 = 11126688 from by norm_num]
      exact lucas_ne_one (r := 22253376) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22253377 - 1) / 3 = 7417792 from by norm_num]
      exact lucas_ne_one (r := 65535) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_115903).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22253377 - 1) / 115903 = 192 from by norm_num]
      exact lucas_ne_one (r := 5657811) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_414721 : Nat.Prime 414721 := by
  refine lucas_primality 414721 (13 : ZMod 414721) ?_ (fun q hq hd => ?_)
  · rw [show 414721 - 1 = 414720 from by norm_num]
    reduce_mod_char
  · have e : 414721 - 1 = [2 ^ 10, 3 ^ 4, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (414721 - 1) / 2 = 207360 from by norm_num]
      exact lucas_ne_one (r := 414720) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (414721 - 1) / 3 = 138240 from by norm_num]
      exact lucas_ne_one (r := 114624) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (414721 - 1) / 5 = 82944 from by norm_num]
      exact lucas_ne_one (r := 278647) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_17029 : Nat.Prime 17029 := by
  refine lucas_primality 17029 (10 : ZMod 17029) ?_ (fun q hq hd => ?_)
  · rw [show 17029 - 1 = 17028 from by norm_num]
    reduce_mod_char
  · have e : 17029 - 1 = [2 ^ 2, 3 ^ 2, 11 ^ 1, 43 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17029 - 1) / 2 = 8514 from by norm_num]
      exact lucas_ne_one (r := 17028) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17029 - 1) / 3 = 5676 from by norm_num]
      exact lucas_ne_one (r := 5519) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17029 - 1) / 11 = 1548 from by norm_num]
      exact lucas_ne_one (r := 9525) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17029 - 1) / 43 = 396 from by norm_num]
      exact lucas_ne_one (r := 4742) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_6096383 : Nat.Prime 6096383 := by
  refine lucas_primality 6096383 (5 : ZMod 6096383) ?_ (fun q hq hd => ?_)
  · rw [show 6096383 - 1 = 6096382 from by norm_num]
    reduce_mod_char
  · have e : 6096383 - 1 = [2 ^ 1, 179 ^ 1, 17029 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6096383 - 1) / 2 = 3048191 from by norm_num]
      exact lucas_ne_one (r := 6096382) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6096383 - 1) / 179 = 34058 from by norm_num]
      exact lucas_ne_one (r := 47568) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_17029).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6096383 - 1) / 17029 = 358 from by norm_num]
      exact lucas_ne_one (r := 1673662) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_44479210368001 : Nat.Prime 44479210368001 := by
  refine lucas_primality 44479210368001 (13 : ZMod 44479210368001) ?_ (fun q hq hd => ?_)
  · rw [show 44479210368001 - 1 = 44479210368000 from by norm_num]
    reduce_mod_char
  · have e : 44479210368001 - 1 = [2 ^ 10, 3 ^ 1, 5 ^ 3, 19 ^ 1, 6096383 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44479210368001 - 1) / 2 = 22239605184000 from by norm_num]
      exact lucas_ne_one (r := 44479210368000) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44479210368001 - 1) / 3 = 14826403456000 from by norm_num]
      exact lucas_ne_one (r := 29675938452837) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44479210368001 - 1) / 5 = 8895842073600 from by norm_num]
      exact lucas_ne_one (r := 29879495865351) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44479210368001 - 1) / 19 = 2341011072000 from by norm_num]
      exact lucas_ne_one (r := 39983607103527) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_6096383).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (44479210368001 - 1) / 6096383 = 7296000 from by norm_num]
      exact lucas_ne_one (r := 24431302149507) (by push_cast; reduce_mod_char) (by norm_num)


-- Section 3. Exact 65537-valuation balance and odd-valuation donor forcing.

private lemma exists_odd_of_odd_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hodd : Odd (∑ x ∈ s, f x)) :
    ∃ x ∈ s, Odd (f x) := by
  induction s using Finset.induction_on with
  | empty => simp at hodd
  | insert a t ha ih =>
    rw [Finset.sum_insert ha] at hodd
    rcases Nat.even_or_odd (f a) with he | ho
    · have ht : Odd (∑ x ∈ t, f x) := by
        rcases he with ⟨k, hk⟩
        rcases hodd with ⟨m, hm⟩
        exact ⟨m - k, by omega⟩
      obtain ⟨x, hx, hxo⟩ := ih ht
      exact ⟨x, Finset.mem_insert_of_mem hx, hxo⟩
    · exact ⟨a, Finset.mem_insert_self a t, ho⟩

private lemma odd_of_add_eq_even {v s e : ℕ} (h : (v + 1) + s = e) (he : e % 2 = 0) (hv : Even v) :
    Odd s := by
  rcases hv with ⟨m, rfl⟩
  exact ⟨(e - (m + m + 1)) / 2, by omega⟩

theorem fermat_four_valuation_balance {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hEven : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ha16 : padicValNat 2 n % 32 = 16) (h65537 : 65537 ∈ S)
    (hval : padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1) :
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ n.factorization 65537 ∧
    (Even (padicValNat 65537 (padicValNat 2 n)) →
      padicValNat 65537 (padicValNat 2 n) + 2 ≤ n.factorization 65537 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧
        Odd (padicValNat 65537 (1 + q ^ n.factorization q))) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega)
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have h65537pf : 65537 ∈ n.primeFactors := by
    obtain ⟨_, _, hsq⟩ := (hS 65537).mp h65537
    exact Nat.mem_primeFactors.mpr ⟨fermat_four_prime,
      (dvd_pow_self 65537 (by norm_num : (2 : ℕ) ≠ 0)).trans hsq, hn0⟩
  have h65537in : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65537pf⟩
  let R := (n.primeFactors.erase 2).erase 65537
  have hprod : (1 + 2 ^ n.factorization 2) *
      ((1 + 65537 ^ n.factorization 65537) * ∏ q ∈ R, (1 + q ^ n.factorization q)) = 2 * n := by
    have h1 := prod_eq_two_mul h
    rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.mul_prod_erase _ _ h65537in] at h1
    exact h1
  have hprod_ne : ∏ q ∈ R, (1 + q ^ n.factorization q) ≠ 0 :=
    (Finset.prod_pos (fun q _ => Nat.add_pos_left Nat.one_pos _)).ne'
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)
  have hne2 : 1 + 65537 ^ n.factorization 65537 ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)
  have hfeq := congrArg (fun m : ℕ => m.factorization 65537) hprod
  rw [Nat.factorization_mul hne1 (mul_ne_zero hne2 hprod_ne),
      Nat.factorization_mul hne2 hprod_ne,
      Nat.factorization_mul two_ne_zero hn0,
      Nat.factorization_prod (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _))] at hfeq
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply] at hfeq
  have hf2 : (2 : ℕ).factorization 65537 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have hf_self : (1 + 65537 ^ n.factorization 65537).factorization 65537 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hepos : n.factorization 65537 ≠ 0 := Nat.ne_of_gt (fact_pos h65537pf)
    have hpow : 65537 ∣ 65537 ^ n.factorization 65537 := dvd_pow_self 65537 hepos
    exact fermat_four_prime.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  have hf_bin : (1 + 2 ^ n.factorization 2).factorization 65537 =
      padicValNat 65537 (padicValNat 2 n) + 1 := by
    rw [Nat.factorization_def _ fermat_four_prime, Nat.factorization_def n Nat.prime_two, add_comm]
    exact hval
  rw [hf2, zero_add, hf_self, zero_add, hf_bin] at hfeq
  refine ⟨hfeq ▸ Nat.le_add_right _ _, ?_⟩
  intro heven_v
  have heven_e : n.factorization 65537 % 2 = 0 := hEven 65537 h65537pf (by norm_num)
  have hsum_odd : Odd (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 65537) :=
    odd_of_add_eq_even hfeq heven_e heven_v
  have hsum_pos : 1 ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 65537 := hsum_odd.pos
  obtain ⟨q, hqR, hqodd⟩ := exists_odd_of_odd_sum R _ hsum_odd
  rw [Nat.factorization_def _ fermat_four_prime] at hqodd
  have hqne65537 : q ≠ 65537 := (Finset.mem_erase.mp hqR).1
  have hqer2 : q ∈ n.primeFactors.erase 2 := (Finset.mem_erase.mp hqR).2
  have hqne2 : q ≠ 2 := (Finset.mem_erase.mp hqer2).1
  have hqpf : q ∈ n.primeFactors := (Finset.mem_erase.mp hqer2).2
  exact ⟨by linarith only [hfeq, hsum_pos], q, hqpf, hqne2, hqne65537, hqodd⟩

-- Section 4. Binary cyclotomic forcing and non-divisibility of 2^a + 1 by 5, 17, 257.

private lemma pow_add_one_dvd_of_odd_factor {b c e : ℕ} (he : ∃ k, Odd k ∧ e = c * k) :
    b ^ c + 1 ∣ b ^ e + 1 := by
  obtain ⟨k, hk, rfl⟩ := he
  rw [pow_mul]
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (b ^ c) 1

theorem binary_div_3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha16 : padicValNat 2 n % 32 = 16) (h3 : 3 ∣ padicValNat 2 n) :
    193 ∣ n ∧ 22253377 ∣ n := by
  have ha48 : ∃ k, Odd k ∧ padicValNat 2 n = 48 * k :=
    ⟨padicValNat 2 n / 48, Nat.odd_iff.mpr (by omega), by omega⟩
  have hd : 2 ^ 48 + 1 ∣ 2 ^ padicValNat 2 n + 1 := pow_add_one_dvd_of_odd_factor ha48
  refine ⟨dvd_n_of_dvd_two_pow_add_one h (by norm_num) (by decide)
            (by rw [add_comm]; exact (by norm_num : 193 ∣ 2 ^ 48 + 1).trans hd),
          dvd_n_of_dvd_two_pow_add_one h lprime_22253377 (by decide)
            (by rw [add_comm]; exact (by norm_num : 22253377 ∣ 2 ^ 48 + 1).trans hd)⟩

theorem binary_div_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha16 : padicValNat 2 n % 32 = 16) (h5 : 5 ∣ padicValNat 2 n) :
    414721 ∣ n ∧ 44479210368001 ∣ n := by
  have ha80 : ∃ k, Odd k ∧ padicValNat 2 n = 80 * k :=
    ⟨padicValNat 2 n / 80, Nat.odd_iff.mpr (by omega), by omega⟩
  have hd : 2 ^ 80 + 1 ∣ 2 ^ padicValNat 2 n + 1 := pow_add_one_dvd_of_odd_factor ha80
  refine ⟨dvd_n_of_dvd_two_pow_add_one h lprime_414721 (by decide)
            (by rw [add_comm]; exact (by norm_num : 414721 ∣ 2 ^ 80 + 1).trans hd),
          dvd_n_of_dvd_two_pow_add_one h lprime_44479210368001 (by decide)
            (by rw [add_comm]; exact (by norm_num : 44479210368001 ∣ 2 ^ 80 + 1).trans hd)⟩

private lemma not_dvd_two_pow_add_one_of_pow_mod_one {a m p : ℕ}
    (hm : m ∣ a) (hpm : (2 ^ m) % p = 1) (hp : 2 < p) : ¬ p ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hm
  intro hd
  have hmod := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, Nat.pow_mod, hpm, one_pow] at hmod
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % p = 2 := Nat.mod_eq_of_lt hp
  rw [h1, h2] at hmod
  omega

-- Section 5. Enhanced seed amplification with order and non-base tracking.

private lemma seed_dvd_stage {x p : ℕ} (hp : Odd p) :
    ∀ j, x + 1 ∣ x ^ (p ^ j) + 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => exact ih.trans (Erdos1052AnySeedAmplification.seed_dvd_next hp j)

theorem seed_has_distinct_primes_strong
    {x p : ℕ} (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ U : Finset ℕ, U.card = j + 1 ∧
      ∀ r ∈ U, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ x ^ (p ^ j) + 1 ∧
        (r = p ∨ (¬ r ∣ x + 1 ∧ p ∣ r - 1)) := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro r hr
    rcases Finset.mem_singleton.mp hr with rfl
    exact ⟨hp, hp2, hp3, by simpa using hpx, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨U, hcard, hU⟩ := ih
    obtain ⟨q, hq, hq2, hq3, hqNew, hqOld, hqOrd⟩ :=
      Erdos1052AnySeedAmplification.primitive_prime hx3 hp hp2 hp3 hpx j
    have hqU : q ∉ U := fun h => hqOld (hU q h).2.2.2.1
    have hqNotBase : ¬ q ∣ x + 1 :=
      fun h => hqOld (h.trans (seed_dvd_stage (hp.odd_of_ne_two hp2) j))
    have hqOrd1 : p ∣ q - 1 := (dvd_pow_self p (Nat.succ_ne_zero j)).trans hqOrd
    refine ⟨insert q U, by rw [Finset.card_insert_of_notMem hqU, hcard], ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrU
    · exact ⟨hq, hq2, hq3, hqNew, Or.inr ⟨hqNotBase, hqOrd1⟩⟩
    · obtain ⟨hrp, hr2, hr3, hrd, hre⟩ := hU r hrU
      exact ⟨hrp, hr2, hr3, hrd.trans (Erdos1052AnySeedAmplification.seed_dvd_next
        (hp.odd_of_ne_two hp2) j), hre⟩

theorem source_seed_set_strong {n q c p j : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hqPF : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hBase : (q ^ c) % 3 = 1) (hSeed : p ∣ q ^ c + 1)
    (hExponent : ∃ k, Odd k ∧ n.factorization q = c * (p ^ j) * k) :
    ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card = j + 1 ∧
      ∀ r ∈ U, r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q ∧
        (r = p ∨ (¬ r ∣ q ^ c + 1 ∧ p ∣ r - 1)) := by
  obtain ⟨k, hk, he⟩ := hExponent
  have hqP := Nat.prime_of_mem_primeFactors hqPF
  have hqPos := fact_pos hqPF
  obtain ⟨U, hUCard, hU⟩ := seed_has_distinct_primes_strong hBase hp hp2 hp3 hSeed j
  have hPow : ((q ^ c) ^ (p ^ j)) ^ k = q ^ n.factorization q := by
    rw [← pow_mul, ← pow_mul, he, Nat.mul_assoc]
  have hLift : (q ^ c) ^ (p ^ j) + 1 ∣ 1 + q ^ n.factorization q := by
    have hDiv := hk.nat_add_dvd_pow_add_pow ((q ^ c) ^ (p ^ j)) 1
    simpa only [one_pow, hPow, add_comm 1] using hDiv
  have hFacts (r : ℕ) (hr : r ∈ U) :
      r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q ∧
        (r = p ∨ (¬ r ∣ q ^ c + 1 ∧ p ∣ r - 1)) := by
    obtain ⟨hrP, hr2, hr3, hrD, hre⟩ := hU r hr
    exact ⟨hrP, hr2, hr3, hrD.trans hLift, hre⟩
  have hSubset : U ⊆ S := by
    intro r hr
    obtain ⟨hrP, hr2, hr3, hrD, _⟩ := hFacts r hr
    have hRd := dvd_of_dvd_two_mul (cop2 hrP hr2) (dvd_two_mul_of_src h hqPF hrD)
    exact mem_S_of_mod3_two h.2.ne' hS hEven hrP hr2 hr3 hRd
  have hqOutside : q ∉ U := by
    intro hqU
    have hqPower := dvd_pow_self q (by omega : n.factorization q ≠ 0)
    have hqPlus := (hFacts q hqU).2.2.2.1
    rw [add_comm 1] at hqPlus
    exact hqP.not_dvd_one ((Nat.dvd_add_iff_right hqPower).mpr hqPlus)
  exact ⟨U, hSubset, hqOutside, hUCard, fun r hr => (hFacts r hr).2.2⟩

theorem binary_fermat_four_support_plus_two {n j s1 s2 : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (ha16 : padicValNat 2 n % 32 = 16) (hj : 65537 ^ j ∣ padicValNat 2 n)
    (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (hne12 : s1 ≠ s2)
    (hne1 : s1 ≠ 65537) (hne2 : s2 ≠ 65537)
    (hnd1 : ¬ 65537 ∣ s1 - 1) (hnd2 : ¬ 65537 ∣ s2 - 1) : j + 3 ≤ S.card := by
  have hn2 : 2 ∣ n := (dvd_iff_padicValNat_ne_zero h.2.ne').mpr (by omega)
  have hnF := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, h.2.ne'⟩
  have hFact : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hCoprime : (65537 ^ j).Coprime 16 := (by decide : Nat.Coprime 65537 16).pow_left j
  obtain ⟨k, hk, hE⟩ := odd_cofactor_of_seed_exponent hCoprime
    ⟨padicValNat 2 n / 16, Nat.odd_iff.mpr (by omega), by omega⟩ hj
  obtain ⟨U, hU, _, hCard, hUprop⟩ := source_seed_set_strong (c := 16) (p := 65537) (j := j)
    h hS hEven hnF fermat_four_prime (by decide) (by decide) (by decide) (by decide)
    ⟨k, hk, hFact.trans hE⟩
  have hs1U : s1 ∉ U := by
    intro hm
    rcases (hUprop s1 hm).2.2 with rfl | ⟨_, hd⟩
    · exact hne1 rfl
    · exact hnd1 hd
  have hs2U : s2 ∉ U := by
    intro hm
    rcases (hUprop s2 hm).2.2 with rfl | ⟨_, hd⟩
    · exact hne2 rfl
    · exact hnd2 hd
  have hsub : insert s1 (insert s2 U) ⊆ S :=
    Finset.insert_subset hs1 (Finset.insert_subset hs2 hU)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne12, hs1U]),
      Finset.card_insert_of_notMem hs2U, hCard] at hle
  omega

theorem binary_fermat_four_support_plus_one {n j s1 : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (ha16 : padicValNat 2 n % 32 = 16) (hj : 65537 ^ j ∣ padicValNat 2 n)
    (hs1 : s1 ∈ S) (hne1 : s1 ≠ 65537) (hnd1 : ¬ 65537 ∣ s1 - 1) : j + 2 ≤ S.card := by
  have hn2 : 2 ∣ n := (dvd_iff_padicValNat_ne_zero h.2.ne').mpr (by omega)
  have hnF := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, h.2.ne'⟩
  have hFact : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hCoprime : (65537 ^ j).Coprime 16 := (by decide : Nat.Coprime 65537 16).pow_left j
  obtain ⟨k, hk, hE⟩ := odd_cofactor_of_seed_exponent hCoprime
    ⟨padicValNat 2 n / 16, Nat.odd_iff.mpr (by omega), by omega⟩ hj
  obtain ⟨U, hU, _, hCard, hUprop⟩ := source_seed_set_strong (c := 16) (p := 65537) (j := j)
    h hS hEven hnF fermat_four_prime (by decide) (by decide) (by decide) (by decide)
    ⟨k, hk, hFact.trans hE⟩
  have hs1U : s1 ∉ U := by
    intro hm
    rcases (hUprop s1 hm).2.2 with rfl | ⟨_, hd⟩
    · exact hne1 rfl
    · exact hnd1 hd
  have hle := Finset.card_le_card (Finset.insert_subset hs1 hU)
  rw [Finset.card_insert_of_notMem hs1U, hCard] at hle
  omega

theorem fermat_four_power_seed_support_plus_two {n c p t k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h65537 : 65537 ∈ S) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hBase : (65537 ^ c) % 3 = 1) (hSeed : p ∣ 65537 ^ c + 1)
    (hCop : p.Coprime c) (hExp : ∃ u, Odd u ∧ n.factorization 65537 = c * u)
    (htS : t ∈ S) (ht65537 : t ≠ 65537) (htp : t ≠ p) (htDvd : t ∣ 65537 ^ c + 1)
    (hk : p ^ k ∣ n.factorization 65537) : k + 3 ≤ S.card := by
  obtain ⟨_, _, h65537sq⟩ := (hS 65537).mp h65537
  have h65537pf : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨fermat_four_prime,
      (dvd_pow_self 65537 (by decide : (2 : ℕ) ≠ 0)).trans h65537sq, h.2.ne'⟩
  obtain ⟨u, hu, hEu⟩ := odd_cofactor_of_seed_exponent (hCop.pow_left k) hExp hk
  obtain ⟨U, hU, h65537U, hCard, hUprop⟩ := source_seed_set_strong (q := 65537) (c := c) (p := p) (j := k)
    h hS hEven h65537pf hp hp2 hp3 hBase hSeed ⟨u, hu, hEu⟩
  have htU : t ∉ U := by
    intro hm
    rcases (hUprop t hm).2.2 with rfl | ⟨hnd, _⟩
    · exact htp rfl
    · exact hnd htDvd
  have hle := Finset.card_le_card (Finset.insert_subset h65537 (Finset.insert_subset htS hU))
  rw [Finset.card_insert_of_notMem (by simp [ht65537.symm, h65537U]),
      Finset.card_insert_of_notMem htU, hCard] at hle
  omega

-- Section 6. Exact 2-adic companion prime for 65537^(2^t) + 1.

theorem fermat_four_pow_two_shape (t : ℕ) :
    ∃ w : ℕ, 65537 ^ (2 ^ t) = 1 + 2 ^ (16 + t) * (2 * w + 1) := by
  induction t with
  | zero => exact ⟨0, by norm_num⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 2 ^ (14 + t) * (2 * w + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hw]
    have h1 : 2 ^ (16 + (t + 1)) = 2 * 2 ^ (16 + t) := by
      rw [show 16 + (t + 1) = (16 + t) + 1 by omega, pow_succ, mul_comm]
    have h2 : 2 ^ (16 + t) * 2 ^ (16 + t) = 2 ^ (16 + (t + 1)) * (2 * 2 ^ (14 + t)) := by
      rw [← pow_add, ← pow_succ', ← pow_add]
      congr 1
      omega
    calc (1 + 2 ^ (16 + t) * (2 * w + 1)) ^ 2
        = 1 + 2 * 2 ^ (16 + t) * (2 * w + 1) +
            (2 ^ (16 + t) * 2 ^ (16 + t)) * (2 * w + 1) ^ 2 := by ring
      _ = 1 + 2 ^ (16 + (t + 1)) * (2 * w + 1) +
            2 ^ (16 + (t + 1)) * (2 * 2 ^ (14 + t)) * (2 * w + 1) ^ 2 := by rw [← h1, h2]
      _ = 1 + 2 ^ (16 + (t + 1)) * (2 * (w + 2 ^ (14 + t) * (2 * w + 1) ^ 2) + 1) := by ring

theorem list_prod_mod_one (l : List ℕ) (D : ℕ)
    (h : ∀ q ∈ l, ∃ k : ℕ, q = 1 + D * k) :
    ∃ k : ℕ, l.prod = 1 + D * k := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih (fun q hq => h q (by simp [hq]))
    exact ⟨a + b + D * a * b, by rw [List.prod_cons, ha, hb]; ring⟩

theorem order_dvd_of_dvd_pow_two_add_one {x q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ x ^ (2 ^ t) + 1) : 2 ^ (t + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hzero : (x : ZMod q) ^ (2 ^ t) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hne : (x : ZMod q) ≠ 0 := by
    intro h0
    simp [h0] at hzero
  have hpow : (x : ZMod q) ^ (2 ^ t) = -1 := by linear_combination hzero
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have hnot : (x : ZMod q) ^ (2 ^ t) ≠ 1 := by
    intro h1
    apply htwo
    linear_combination hzero - h1
  have hord : orderOf (x : ZMod q) = 2 ^ (t + 1) := by
    apply orderOf_eq_prime_pow hnot
    rw [pow_succ, pow_mul, hpow]
    ring
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hne

theorem fermat_four_companion (t : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 65537 ∧ q ∣ 65537 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 16) ∣ q - 1 := by
  obtain ⟨w, hw⟩ := fermat_four_pow_two_shape t
  let f := 1 + 2 ^ (15 + t) * (2 * w + 1)
  have hf_eq : 65537 ^ (2 ^ t) + 1 = 2 * f := by
    rw [hw]
    dsimp [f]
    have hpow : 2 ^ (16 + t) = 2 * 2 ^ (15 + t) := by
      rw [show 16 + t = (15 + t) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    ring
  have hf_ne : f ≠ 0 := by dsimp [f]; positivity
  have hex : ∃ q ∈ f.primeFactorsList, ¬ ∃ k : ℕ, q = 1 + 2 ^ (t + 16) * k := by
    by_contra! hall
    obtain ⟨k, hk⟩ := list_prod_mod_one _ _ hall
    rw [Nat.prod_primeFactorsList hf_ne] at hk
    have hpow : 2 ^ (t + 16) = 2 ^ (15 + t) * 2 := by
      rw [show t + 16 = (15 + t) + 1 by omega, pow_succ]
    have hcancel : 2 ^ (15 + t) * (2 * w + 1) = 2 ^ (15 + t) * (2 * k) := by
      dsimp [f] at hk
      rw [hpow] at hk
      linarith
    have hodd_even := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (15 + t)) hcancel
    omega
  obtain ⟨q, hqmem, hqnot⟩ := hex
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
  have hqf : q ∣ f := Nat.dvd_of_mem_primeFactorsList hqmem
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hf_odd : f % 2 = 1 := by
      dsimp [f]
      have h2d : 2 ∣ 2 ^ (15 + t) := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := h2d
      rw [hm, mul_assoc]
      omega
    have := Nat.mod_eq_zero_of_dvd hqf
    omega
  have hqdvd : q ∣ 65537 ^ (2 ^ t) + 1 := hf_eq.symm ▸ dvd_mul_of_dvd_right hqf 2
  have hq65537 : q ≠ 65537 := by
    rintro rfl
    have hpow : 65537 ∣ 65537 ^ (2 ^ t) := dvd_pow_self 65537 (pow_ne_zero t (by decide))
    exact fermat_four_prime.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hqdvd)
  have hnd : ¬ 2 ^ (t + 16) ∣ q - 1 := by
    rintro ⟨k, hk⟩
    apply hqnot
    refine ⟨k, ?_⟩
    have h1 : 1 ≤ q := hqp.one_lt.le
    omega
  exact ⟨q, hqp, hq2, hq65537, hqdvd, order_dvd_of_dvd_pow_two_add_one hqp hq2 hqdvd, hnd⟩

-- Section 7. Lifting divisors of 65537^c + 1 into n and S, and the second prime of 65537^16 + 1.

private lemma dvd_n_of_dvd_fermat_four_pow {n c p : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h65537 : 65537 ∈ S)
    (hExp : ∃ u, Odd u ∧ n.factorization 65537 = c * u)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 65537 ^ c + 1) : p ∣ n := by
  obtain ⟨_, _, h65537sq⟩ := (hS 65537).mp h65537
  have h65537pf : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨fermat_four_prime,
      (dvd_pow_self 65537 (by decide : (2 : ℕ) ≠ 0)).trans h65537sq, h.2.ne'⟩
  have h1 : p ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [add_comm]
    exact hd.trans (pow_add_one_dvd_of_odd_factor hExp)
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h65537pf h1)

theorem second_prime_fermat_four_16 :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 65537 ∧ q ≠ 4365089 ∧ q % 3 = 2 ∧
      q ∣ 65537 ^ 16 + 1 ∧ 32 ∣ q - 1 := by
  have hfact : 65537 ^ 16 + 1 = 2 * 4365089 * 13266666730710030390410092825715456794505305089811659925923272412145889 := by norm_num
  have hM3 : 13266666730710030390410092825715456794505305089811659925923272412145889 % 3 = 2 := by norm_num
  obtain ⟨q, hqp, hqM, hq3⟩ := exists_prime_mod3 13266666730710030390410092825715456794505305089811659925923272412145889 hM3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hM2 : 13266666730710030390410092825715456794505305089811659925923272412145889 % 2 = 1 := by norm_num
    have := Nat.mod_eq_zero_of_dvd hqM
    omega
  have hq4365089 : q ≠ 4365089 := by
    rintro rfl
    have hnd : ¬ 4365089 ∣ 13266666730710030390410092825715456794505305089811659925923272412145889 := by norm_num
    exact hnd hqM
  have hqdvd : q ∣ 65537 ^ 16 + 1 := hfact.symm ▸ dvd_mul_of_dvd_right hqM _
  have hq65537 : q ≠ 65537 := by
    rintro rfl
    have hpow : 65537 ∣ 65537 ^ 16 := dvd_pow_self 65537 (by decide)
    exact fermat_four_prime.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hqdvd)
  have hqord : 32 ∣ q - 1 := by
    simpa only [show (2 : ℕ) ^ (4 + 1) = 32 by decide] using
      order_dvd_of_dvd_pow_two_add_one (t := 4) hqp hq2 (by simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using hqdvd)
  exact ⟨q, hqp, hq2, hq65537, hq4365089, hq3, hqdvd, hqord⟩

-- Section 8. Main reduction theorem.

private lemma exp_split_2 {e : ℕ} (h : e % 4 = 2) : ∃ u, Odd u ∧ e = 2 * u :=
  ⟨e / 2, Nat.odd_iff.mpr (by omega), by omega⟩

private lemma exp_split_4 {e : ℕ} (h : e % 8 = 4) : ∃ u, Odd u ∧ e = 4 * u :=
  ⟨e / 4, Nat.odd_iff.mpr (by omega), by omega⟩

private lemma exp_split_8 {e : ℕ} (h : e % 16 = 8) : ∃ u, Odd u ∧ e = 8 * u :=
  ⟨e / 8, Nat.odd_iff.mpr (by omega), by omega⟩

private lemma exp_split_16 {e : ℕ} (h : e % 32 = 16) : ∃ u, Odd u ∧ e = 16 * u :=
  ⟨e / 16, Nat.odd_iff.mpr (by omega), by omega⟩

private lemma dvd_16_of_even {e : ℕ} (h2 : e % 2 = 0) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4)
    (h16 : e % 16 ≠ 8) : 16 ∣ e := ⟨e / 16, by omega⟩

private lemma dvd_4_of_mod32 {a : ℕ} (h : a % 32 = 16) : 4 ∣ a := ⟨a / 4, by omega⟩

private lemma dvd_8_of_mod32 {a : ℕ} (h : a % 32 = 16) : 8 ∣ a := ⟨a / 8, by omega⟩

private lemma dvd_16_of_mod32 {a : ℕ} (h : a % 32 = 16) : 16 ∣ a := ⟨a / 16, by omega⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)),
    fun n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha16 h65537 h65537a hval hranks => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h65537pf : 65537 ∈ n.primeFactors := by
    obtain ⟨_, _, hsq⟩ := (hS 65537).mp h65537
    exact Nat.mem_primeFactors.mpr ⟨fermat_four_prime,
      (dvd_pow_self 65537 (by norm_num : (2 : ℕ) ≠ 0)).trans hsq, hn0⟩
  have he_even : n.factorization 65537 % 2 = 0 := hq2 65537 h65537pf (by norm_num)
  have ⟨hbal_le, hbal_donor⟩ := fermat_four_valuation_balance h hS hq2 ha16 h65537 hval
  have hdiv3 : 3 ∣ padicValNat 2 n → 193 ∣ n ∧ 22253377 ∣ n := binary_div_3 h ha16
  have hdiv5 : 5 ∣ padicValNat 2 n → 414721 ∣ n ∧ 44479210368001 ∣ n := binary_div_5 h ha16
  by_cases he4 : n.factorization 65537 % 4 = 2
  · have hExp2 : ∃ u, Odd u ∧ n.factorization 65537 = 2 * u := exp_split_2 he4
    have h5S : 5 ∈ S := mem_S_of_mod3_two hn0 hS hq2 (by norm_num) (by norm_num) (by norm_num)
      (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp2 (by norm_num) (by norm_num) (by norm_num))
    have h8681S : 8681 ∈ S := mem_S_of_mod3_two hn0 hS hq2 lprime_8681 (by norm_num) (by norm_num)
      (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp2 lprime_8681 (by norm_num) (by norm_num))
    have h49477 : 49477 ∣ n :=
      dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp2 lprime_49477 (by norm_num) (by norm_num)
    have hnot5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_of_pow_mod_one (dvd_4_of_mod32 ha16) (by norm_num) (by norm_num)
    have hbin3 : ∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card := fun j hj =>
      binary_fermat_four_support_plus_two h hS hq2 ha16 hj h5S h8681S
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hseed5 : ∀ k, 5 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
      fermat_four_power_seed_support_plus_two (c := 2) (p := 5) (t := 8681)
        h hS hq2 h65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)) hExp2 h8681S (by norm_num) (by norm_num) (by norm_num) hk
    have hseed8681 : ∀ k, 8681 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
      fermat_four_power_seed_support_plus_two (c := 2) (p := 8681) (t := 5)
        h hS hq2 h65537 lprime_8681 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((Nat.coprime_primes lprime_8681 Nat.prime_two).mpr (by norm_num)) hExp2 h5S (by norm_num) (by norm_num) (by norm_num) hk
    exact (h1 n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha16 h65537 h65537a hval hranks
      hbal_le hbal_donor hdiv3 hdiv5 he4 h5S h8681S h49477 hnot5 hbin3 hseed5 hseed8681).trans
      (le_max_left _ _)
  · by_cases he8 : n.factorization 65537 % 8 = 4
    · have hExp4 : ∃ u, Odd u ∧ n.factorization 65537 = 4 * u := exp_split_4 he8
      have h17S : 17 ∈ S := mem_S_of_mod3_two hn0 hS hq2 (by norm_num) (by norm_num) (by norm_num)
        (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp4 (by norm_num) (by norm_num) (by norm_num))
      have hbigS : 542584411746660593 ∈ S :=
        mem_S_of_mod3_two hn0 hS hq2 lprime_542584411746660593 (by norm_num) (by norm_num)
          (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp4 lprime_542584411746660593 (by norm_num) (by norm_num))
      have hnot17 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 :=
        not_dvd_two_pow_add_one_of_pow_mod_one (dvd_8_of_mod32 ha16) (by norm_num) (by norm_num)
      have hbin3 : ∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card := fun j hj =>
        binary_fermat_four_support_plus_two h hS hq2 ha16 hj h17S hbigS
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hseed17 : ∀ k, 17 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
        fermat_four_power_seed_support_plus_two (c := 4) (p := 17) (t := 542584411746660593)
          h hS hq2 h65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow_right 2) hExp4 hbigS (by norm_num) (by norm_num) (by norm_num) hk
      have hseedBig : ∀ k, 542584411746660593 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
        fermat_four_power_seed_support_plus_two (c := 4) (p := 542584411746660593) (t := 17)
          h hS hq2 h65537 lprime_542584411746660593 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (((Nat.coprime_primes lprime_542584411746660593 Nat.prime_two).mpr (by norm_num)).pow_right 2)
          hExp4 h17S (by norm_num) (by norm_num) (by norm_num) hk
      exact (h2 n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha16 h65537 h65537a hval hranks
        hbal_le hbal_donor hdiv3 hdiv5 he8 h17S hbigS hnot17 hbin3 hseed17 hseedBig).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases he16 : n.factorization 65537 % 16 = 8
      · have hExp8 : ∃ u, Odd u ∧ n.factorization 65537 = 8 * u := exp_split_8 he16
        have h257S : 257 ∈ S := mem_S_of_mod3_two hn0 hS hq2 (by norm_num) (by norm_num) (by norm_num)
          (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp8 (by norm_num) (by norm_num) (by norm_num))
        have h311537S : 311537 ∈ S :=
          mem_S_of_mod3_two hn0 hS hq2 lprime_311537 (by norm_num) (by norm_num)
            (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp8 lprime_311537 (by norm_num) (by norm_num))
        have h70569649 : 70569649 ∣ n :=
          dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp8 lprime_70569649 (by norm_num) (by norm_num)
        have h73870129 : 73870129 ∣ n :=
          dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp8 lprime_73870129 (by norm_num) (by norm_num)
        have h407 : 407692659264049 ∣ n :=
          dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp8 lprime_407692659264049 (by norm_num) (by norm_num)
        have hnot257 : ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 :=
          not_dvd_two_pow_add_one_of_pow_mod_one (dvd_16_of_mod32 ha16) (by norm_num) (by norm_num)
        have hbin3 : ∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 3 ≤ S.card := fun j hj =>
          binary_fermat_four_support_plus_two h hS hq2 ha16 hj h257S h311537S
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hseed257 : ∀ k, 257 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
          fermat_four_power_seed_support_plus_two (c := 8) (p := 257) (t := 311537)
            h hS hq2 h65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow_right 3) hExp8 h311537S (by norm_num) (by norm_num) (by norm_num) hk
        have hseed311537 : ∀ k, 311537 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
          fermat_four_power_seed_support_plus_two (c := 8) (p := 311537) (t := 257)
            h hS hq2 h65537 lprime_311537 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (((Nat.coprime_primes lprime_311537 Nat.prime_two).mpr (by norm_num)).pow_right 3)
            hExp8 h257S (by norm_num) (by norm_num) (by norm_num) hk
        exact (h3 n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha16 h65537 h65537a hval hranks
          hbal_le hbal_donor hdiv3 hdiv5 he16 h257S h311537S h70569649 h73870129 h407 hnot257
          hbin3 hseed257 hseed311537).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have hd16 : 16 ∣ n.factorization 65537 := dvd_16_of_even he_even he4 he8 he16
        have hcomp : ∀ t u, 4 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
            ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ q ∣ 65537 ^ (2 ^ t) + 1 ∧
              2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 16) ∣ q - 1 := by
          intro t u _ hu hEq
          obtain ⟨q, hqp, hq2', hq65537, hqdvd, hqlo, hqhi⟩ := fermat_four_companion t
          have hqn : q ∣ n := dvd_n_of_dvd_fermat_four_pow h hS h65537 ⟨u, hu, hEq⟩ hqp hq2' hqdvd
          exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩, hq2', hq65537, hqdvd, hqlo, hqhi⟩
        have hmod32 : n.factorization 65537 % 32 = 16 →
            4365089 ∈ S ∧
            (∃ q ∈ S, q ≠ 65537 ∧ q ≠ 4365089 ∧ q ∣ 65537 ^ 16 + 1 ∧ 32 ∣ q - 1) ∧
            (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 2 ≤ S.card) ∧
            (∀ k, 4365089 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card) := by
          intro he32
          have hExp16 : ∃ u, Odd u ∧ n.factorization 65537 = 16 * u := exp_split_16 he32
          have h4365089dvd : 4365089 ∣ 65537 ^ 16 + 1 :=
            ⟨2 * 13266666730710030390410092825715456794505305089811659925923272412145889, by norm_num⟩
          have h4365089S : 4365089 ∈ S :=
            mem_S_of_mod3_two hn0 hS hq2 lprime_4365089 (by norm_num) (by norm_num)
              (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp16 lprime_4365089 (by norm_num) h4365089dvd)
          obtain ⟨q, hqp, hq2', hq65537, hq4365089, hq3, hqdvd, hqord⟩ := second_prime_fermat_four_16
          have hqS : q ∈ S :=
            mem_S_of_mod3_two hn0 hS hq2 hqp hq2' hq3
              (dvd_n_of_dvd_fermat_four_pow h hS h65537 hExp16 hqp hq2' hqdvd)
          have hbin2 : ∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 2 ≤ S.card := fun j hj =>
            binary_fermat_four_support_plus_one h hS hq2 ha16 hj h4365089S (by norm_num) (by norm_num)
          have hseed4365089 : ∀ k, 4365089 ^ k ∣ n.factorization 65537 → k + 3 ≤ S.card := fun k hk =>
            fermat_four_power_seed_support_plus_two (c := 16) (p := 4365089) (t := q)
              h hS hq2 h65537 lprime_4365089 (by norm_num) (by norm_num) (by norm_num) h4365089dvd
              (((Nat.coprime_primes lprime_4365089 Nat.prime_two).mpr (by norm_num)).pow_right 4)
              hExp16 hqS hq65537 hq4365089 hqdvd hk
          exact ⟨h4365089S, ⟨q, hqS, hq65537, hq4365089, hqdvd, hqord⟩, hbin2, hseed4365089⟩
        exact (h4 n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha16 h65537 h65537a hval hranks
          hbal_le hbal_donor hdiv3 hdiv5 hd16 hcomp hmod32).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R2

