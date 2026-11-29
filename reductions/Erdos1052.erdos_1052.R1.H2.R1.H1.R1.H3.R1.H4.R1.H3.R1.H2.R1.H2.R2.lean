import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2`.

Unconditionally proves for every `n` in this branch:
1. `¬ 65537 ∣ padicValNat 2 n` and `2 ∣ n.factorization 65537`.
2. A sharpened Graham no-3 sparse-kernel exclusion with quadratic repeated-prime factors:
   `¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧ ∏ z ∈ S, (z^2 + 1) / (z * (z - 2 - S.card)) ≤ 69 / 50)`.
3. Exact 65537-adic valuation excess whenever `4 ≤ n.factorization 65537`, and LTE second-supplier
   constraints for `5`, `17`, `257` when `e = n.factorization 65537` falls in `2, 4, 8 (mod 16)`.
4. Exhaustive 4-way 2-adic split on `e = n.factorization 65537` (`e % 4 = 2`, `e % 8 = 4`,
   `e % 16 = 8`, `16 ∣ e`) with Lucas-certified forced primes (`5, 8681, 49477`;
   `17, 542584411746660593`; `257, 311537`; `1409`; `641, 21377, 2689`), support cardinality
   upgrades (`3 ≤ S.card` in H1/H2, `4 ≤ S.card` in H3 and `e % 128 = 64`), and an infinite
   2-adic companion prime `r ∣ 65537^(2^t) + 1` with `2^(t+1) ∣ r - 1` for all `t ≥ 4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul kernel_balance path_bound nleaf_bound mersenne_bound exists_child
   facts B_step one_add_le_B two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open Erdos1052FermatFour (fermat_four_prime fermat_four_source_valuation)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) →
    n.factorization 65537 % 4 = 2 →
    5 ∈ S ∧ 8681 ∈ S ∧ 49477 ∣ n ∧ 2 ∣ n.factorization 5 ∧ ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 5 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S ∧ 542584411746660593 ∈ S ∧ 2 ∣ n.factorization 17 ∧ ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 17 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 16 = 8 →
    257 ∈ S ∧ 311537 ∈ S ∧ 2 ∣ n.factorization 257 ∧ ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 257 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (3 ≤ S.card ∨ 5 ∈ S ∨ 7 ∈ S ∨ 11 ∈ S ∨ 13 ∈ S) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 15 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 64 = 32 → 1409 ∈ S ∧ 3 ≤ S.card) →
    (n.factorization 65537 % 128 = 64 → 641 ∈ S ∧ 21377 ∈ S ∧ 2689 ∣ n ∧ 4 ≤ S.card) →
    (∀ t u, 4 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas primality certificates.

lemma lucas_ne_one {p a k c : ℕ} (hc1 : c ≠ 1) (hcp : c < p) (hp : 1 < p)
    (h : (a : ZMod p) ^ k = (c : ZMod p)) : (a : ZMod p) ^ k ≠ 1 := by
  intro he
  rw [he] at h
  have h1 : ((1 : ℕ) : ZMod p) = (c : ZMod p) := by simpa using h
  have : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hcp] at hval
  exact hc1 hval.symm

lemma lprime_1409 : Nat.Prime 1409 := by
  apply lucas_primality 1409 (3 : ZMod 1409) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1409 - 1 : ℕ) = 2 ^ 7 * 11 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 1408) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 992) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_2689 : Nat.Prime 2689 := by
  apply lucas_primality 2689 (19 : ZMod 2689) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (2689 - 1 : ℕ) = 2 ^ 7 * 3 * 7 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 2688) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 391) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 749) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_8681 : Nat.Prime 8681 := by
  apply lucas_primality 8681 (15 : ZMod 8681) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (8681 - 1 : ℕ) = 2 ^ 3 * 5 * 7 * 31 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 8680) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 5966) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 4067) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 4096) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_21377 : Nat.Prime 21377 := by
  apply lucas_primality 21377 (3 : ZMod 21377) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (21377 - 1 : ℕ) = 2 ^ 7 * 167 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 21376) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 13597) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_49477 : Nat.Prime 49477 := by
  apply lucas_primality 49477 (11 : ZMod 49477) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (49477 - 1 : ℕ) = 2 ^ 2 * 3 * 7 * 19 * 31 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · rcases hq.dvd_mul.mp h1a1 with h1a1a | h1a1b
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1a)
          subst this
          exact lucas_ne_one (c := 49476) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1b
          subst this
          exact lucas_ne_one (c := 32788) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 43494) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 12250) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 30327) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_19471 : Nat.Prime 19471 := by
  apply lucas_primality 19471 (11 : ZMod 19471) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (19471 - 1 : ℕ) = 2 * 3 * 5 * 11 * 59 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · rcases hq.dvd_mul.mp h1a1 with h1a1a | h1a1b
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1a1a
          subst this
          exact lucas_ne_one (c := 19470) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1b
          subst this
          exact lucas_ne_one (c := 10642) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 4117) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 12303) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 1442) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_311537 : Nat.Prime 311537 := by
  apply lucas_primality 311537 (3 : ZMod 311537) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (311537 - 1 : ℕ) = 2 ^ 4 * 19471 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact lucas_ne_one (c := 311536) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_19471).mp h2
    subst this
    exact lucas_ne_one (c := 54615) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_70621 : Nat.Prime 70621 := by
  apply lucas_primality 70621 (6 : ZMod 70621) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (70621 - 1 : ℕ) = 2 ^ 2 * 3 * 5 * 11 * 107 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · rcases hq.dvd_mul.mp h1a1 with h1a1a | h1a1b
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1a)
          subst this
          exact lucas_ne_one (c := 70620) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1b
          subst this
          exact lucas_ne_one (c := 33699) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 27926) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 16161) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 56908) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_30341 : Nat.Prime 30341 := by
  apply lucas_primality 30341 (2 : ZMod 30341) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (30341 - 1 : ℕ) = 2 ^ 2 * 5 * 37 * 41 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 30340) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 8792) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 8589) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 20008) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_1274323 : Nat.Prime 1274323 := by
  apply lucas_primality 1274323 (2 : ZMod 1274323) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1274323 - 1 : ℕ) = 2 * 3 * 7 * 30341 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1a1
        subst this
        exact lucas_ne_one (c := 1274322) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 1119710) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 412626) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_30341).mp h2
    subst this
    exact lucas_ne_one (c := 1027664) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_149389981207781 : Nat.Prime 149389981207781 := by
  apply lucas_primality 149389981207781 (10 : ZMod 149389981207781) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (149389981207781 - 1 : ℕ) = 2 ^ 2 * 5 * 83 * 70621 * 1274323 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · rcases hq.dvd_mul.mp h1a1 with h1a1a | h1a1b
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1a)
          subst this
          exact lucas_ne_one (c := 149389981207780) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1b
          subst this
          exact lucas_ne_one (c := 30382433952015) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 69949430125902) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq lprime_70621).mp h1b
      subst this
      exact lucas_ne_one (c := 32793134675863) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_1274323).mp h2
    subst this
    exact lucas_ne_one (c := 94317215322478) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_542584411746660593 : Nat.Prime 542584411746660593 := by
  apply lucas_primality 542584411746660593 (3 : ZMod 542584411746660593) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (542584411746660593 - 1 : ℕ) = 2 ^ 4 * 227 * 149389981207781 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 542584411746660592) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 509894328198784348) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_149389981207781).mp h2
    subst this
    exact lucas_ne_one (c := 288926420626970083) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

-- Section 2. Sharpened Graham no-3 sparse-kernel exclusion with quadratic repeated-prime factors.

lemma no_three_sparse_sq {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hNo3 : ¬ 3 ∣ n) (ha : 144 ≤ padicValNat 2 n) :
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) := by
  rintro ⟨hsize, hprod⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm20 : 20 ≤ n.factorization 2 := by rw [hfac2]; omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnot2 : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) with hPdef
  set M := (n.primeFactors.erase 2).filter (fun r => r ∈ S) with hMdef
  set K := ∏ z ∈ M, z ^ n.factorization z with hKdef
  set K' := ∏ z ∈ M, (1 + z ^ n.factorization z) with hK'def
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have h3notP : 3 ∉ P := fun h3P =>
    hNo3 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h3P).1))
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨_, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hzS
    exact ⟨hzp, hzS, (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq⟩
  have hK0 : 0 < K := Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzS, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzS
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child S
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβval : ∀ p ∈ P, β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    have hne : p ≠ 3 := fun he => h3notP (he ▸ hp)
    exact if_neg hne
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    rw [hβval p hp]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      rw [hβval (g p) h]
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
        (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1)))
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h1 : g q = 1
    · exact (hg q).2.1 h1
    · exact absurd (hgP q hqP h1) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨((hS z).mp hz).1, hsize z hz⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h2q | hodd
    · exact absurd h2q hqP.2
    · omega
  have hβ1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    dsimp only [β]
    norm_num
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) hβ1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hSq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast hsize z hz
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have := hSq z hz
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le) hΛ0
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
    dsimp only [K', K]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity)))
    obtain ⟨hzp, _, he⟩ := hMmem z hz
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
    have hzpos : (0 : ℚ) < z := by linarith
    have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
    rw [div_le_iff₀ (by positivity)]
    have hge1 : 1 ≤ (1 / (z : ℚ) ^ 2) * (z : ℚ) ^ n.factorization z := by
      rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact hpow
    nlinarith
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 69 / 50 := by
    calc (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hSq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 69 / 50 := hprod
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ n.factorization 2 + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (n.factorization 2 + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h' := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h'
      exact h'
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have hpow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm20
    have := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    dsimp only [β]
    norm_num
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hfinal : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (69 / 50) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) *
            ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((K' : ℚ) / K) *
            ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
              ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT hKr0) (hpath.trans hprodL)
            (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
      _ = (1 + 1 / (2 : ℚ) ^ 20) *
            (((K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
              ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((69 / 50) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hM0) (by norm_num)
      _ = (1 + 1 / (2 : ℚ) ^ 20) * (69 / 50) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by ring
  have hlt : (1 + 1 / (2 : ℚ) ^ 20) * (69 / 50) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) < 2 := by
    dsimp only [β]
    norm_num
  linarith

-- Section 3. Cardinality upgrades from the sharpened sparse-kernel exclusion.

lemma card_two_small_prime {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hNo3 : ¬ 3 ∣ n) (hFer : 65537 ∈ S)
    (hcard : 2 ≤ S.card)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50)) :
    3 ≤ S.card ∨ 5 ∈ S ∨ 7 ∈ S ∨ 11 ∈ S ∨ 13 ∈ S := by
  by_cases h3 : 3 ≤ S.card
  · exact Or.inl h3
  right
  have hc2 : S.card = 2 := by omega
  have h1 : (S.erase 65537).card = 1 := by
    rw [Finset.card_erase_of_mem hFer, hc2]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
  have hzS : z ∈ S := Finset.mem_of_mem_erase (hz_eq ▸ Finset.mem_singleton_self z)
  have hz_ne : z ≠ 65537 := Finset.ne_of_mem_erase (hz_eq ▸ Finset.mem_singleton_self z)
  have hSeq : S = {z, 65537} := by
    have := Finset.insert_erase hFer
    rw [hz_eq] at this
    rw [← this, Finset.pair_comm]
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
  have hz3 : z ≠ 3 := fun he => hNo3 (he ▸ (dvd_pow_self z (by norm_num)).trans hzsq)
  have hz5 : 5 ≤ z := by
    have := hzp.two_le
    by_contra hlt
    have : z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact hz2 rfl
    · exact hz3 rfl
    · norm_num at hzp
  by_cases hz17 : 17 ≤ z
  · exfalso
    apply hnot
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [hSeq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> omega
    · rw [hc2, hSeq, Finset.prod_pair hz_ne]
      have hzq : (17 : ℚ) ≤ z := by exact_mod_cast hz17
      have hterm : ((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (2 : ℕ))) ≤ 290 / 221 := by
        have hden : (z : ℚ) - 2 - (2 : ℕ) = (z : ℚ) - 4 := by push_cast; ring
        rw [hden, div_le_iff₀ (by nlinarith)]
        have hfac : 0 ≤ ((z : ℚ) - 17) * (69 * (z : ℚ) + 13) := by nlinarith
        nlinarith
      have hfer : (((65537 : ℚ) ^ 2 + 1) / ((65537 : ℚ) * ((65537 : ℚ) - 2 - (2 : ℕ)))) *
          (290 / 221) ≤ 69 / 50 := by norm_num
      have hpos_fer : (0 : ℚ) ≤ ((65537 : ℚ) ^ 2 + 1) / ((65537 : ℚ) * ((65537 : ℚ) - 2 - (2 : ℕ))) := by
        norm_num
      have hmul := mul_le_mul_of_nonneg_right hterm hpos_fer
      linarith
  · have hcases : z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨
        z = 14 ∨ z = 15 ∨ z = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hzS
    · norm_num at hzp
    · exact Or.inr (Or.inl hzS)
    · norm_num at hzp
    · norm_num at hzp
    · norm_num at hzp
    · exact Or.inr (Or.inr (Or.inl hzS))
    · norm_num at hzp
    · exact Or.inr (Or.inr (Or.inr hzS))
    · norm_num at hzp
    · norm_num at hzp
    · norm_num at hzp

lemma card_ge_three_of_two_large {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha5 : 5 ≤ a) (hb5 : 5 ≤ b)
    (hprod : (((a : ℚ) ^ 2 + 1) / ((a : ℚ) * ((a : ℚ) - 4))) *
      (((b : ℚ) ^ 2 + 1) / ((b : ℚ) * ((b : ℚ) - 4))) ≤ 69 / 50)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50)) :
    3 ≤ S.card := by
  have hsub : ({a, b} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hab] at this
  by_contra hlt
  have hc2 : S.card = 2 := by omega
  have hSeq : S = {a, b} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair hab])).symm
  apply hnot
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hSeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · rw [hc2, hSeq, Finset.prod_pair hab]
    have h1 : (a : ℚ) - 2 - (2 : ℕ) = (a : ℚ) - 4 := by push_cast; ring
    have h2' : (b : ℚ) - 2 - (2 : ℕ) = (b : ℚ) - 4 := by push_cast; ring
    rw [h1, h2']
    exact hprod

lemma card_ge_four_of_three_large {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha6 : 6 ≤ a) (hb6 : 6 ≤ b) (hc6 : 6 ≤ c)
    (hprod : (((a : ℚ) ^ 2 + 1) / ((a : ℚ) * ((a : ℚ) - 5))) *
      (((b : ℚ) ^ 2 + 1) / ((b : ℚ) * ((b : ℚ) - 5))) *
      (((c : ℚ) ^ 2 + 1) / ((c : ℚ) * ((c : ℚ) - 5))) ≤ 69 / 50)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50)) :
    4 ≤ S.card := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h3 : 3 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [hcard3] at this
  by_contra hlt
  have hc3 : S.card = 3 := by omega
  have hSeq : S = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hcard3])).symm
  apply hnot
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hSeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  · rw [hc3, hSeq, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
    have h1 : (a : ℚ) - 2 - (3 : ℕ) = (a : ℚ) - 5 := by push_cast; ring
    have h2' : (b : ℚ) - 2 - (3 : ℕ) = (b : ℚ) - 5 := by push_cast; ring
    have h3' : (c : ℚ) - 2 - (3 : ℕ) = (c : ℚ) - 5 := by push_cast; ring
    rw [h1, h2', h3']
    linarith

-- Section 4. Valuation balances, LTE second-supplier lemmas, and 2-adic companions.

lemma factorization_two_mul_sum {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    n.factorization p = ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hnz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by positivity
  have hfp := congrArg (fun x => x.factorization p) hprod
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)),
    zero_add] at hfp
  exact hfp.symm

lemma factorization_one_add_pow_self_zero {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (1 + p ^ e).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hpow : p ∣ p ^ e := dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)

lemma fermat_four_excess {n q m : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors)
    (hqpf : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq65 : q ≠ 65537)
    (hq1 : n.factorization q = 1)
    (hv2 : padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1)
    (he : m + 1 ≤ n.factorization 65537) :
    65537 ^ m ∣ 1 + q ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r := by
  have hsum := factorization_two_mul_sum h fermat_four_prime (by norm_num)
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have hq_in2 : q ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨hq65, Finset.mem_erase.mpr ⟨hq2, hqpf⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ hq_in2] at hsum
  have h2term : (1 + 2 ^ n.factorization 2).factorization 65537 = 1 := by
    rw [Nat.factorization_def _ fermat_four_prime, Nat.factorization_def n Nat.prime_two, add_comm]
    exact hv2
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization 65537 = 0 :=
    factorization_one_add_pow_self_zero fermat_four_prime (fact_pos h65pf)
  rw [h2term, h65term, zero_add, hq1, pow_one] at hsum
  set rem := ((n.primeFactors.erase 2).erase 65537).erase q
  by_cases hrem0 : ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization 65537 = 0
  · left
    rw [hrem0, add_zero] at hsum
    exact (fermat_four_prime.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mpr (by omega)
  · right
    have hpos : 0 < ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization 65537 :=
      Nat.pos_of_ne_zero hrem0
    obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hr_q : r ≠ q := Finset.ne_of_mem_erase hr
    have hr2 := Finset.mem_of_mem_erase hr
    have hr_65 : r ≠ 65537 := Finset.ne_of_mem_erase hr2
    have hr1 := Finset.mem_of_mem_erase hr2
    have hr_2 : r ≠ 2 := Finset.ne_of_mem_erase hr1
    have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr1
    exact ⟨r, hrpf, hr_2, hr_65, hr_q, Nat.dvd_of_factorization_pos hrpos⟩

lemma second_supplier_of_val_one {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp65 : p ≠ 65537)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors) (hppf : p ∈ n.primeFactors)
    (hp_ge2 : 2 ≤ n.factorization p)
    (hnot2 : ¬ p ∣ 2 ^ padicValNat 2 n + 1)
    (hd1 : p ∣ 65537 ^ d + 1) (hnot2d : ¬ p ^ 2 ∣ 65537 ^ d + 1)
    (he_mod : n.factorization 65537 % (2 * d) = d) (hd0 : 0 < d)
    (hnd : ¬ p ∣ n.factorization 65537) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ 65537 ∧ p ∣ 1 + r ^ n.factorization r := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd_k : Odd (n.factorization 65537 / d) := by
    have h1 := Nat.div_add_mod (n.factorization 65537) (2 * d)
    rw [he_mod] at h1
    have hdiv : n.factorization 65537 / d = 2 * (n.factorization 65537 / (2 * d)) + 1 := by
      have heq : n.factorization 65537 = d * (2 * (n.factorization 65537 / (2 * d)) + 1) := by linarith
      conv_lhs => rw [heq]
      exact Nat.mul_div_cancel_left _ hd0
    exact ⟨n.factorization 65537 / (2 * d), hdiv⟩
  set k := n.factorization 65537 / d
  have he_eq : n.factorization 65537 = d * k := by
    have h1 := Nat.div_add_mod (n.factorization 65537) (2 * d)
    rw [he_mod] at h1
    have hdiv : k = 2 * (n.factorization 65537 / (2 * d)) + 1 := by
      have heq : n.factorization 65537 = d * (2 * (n.factorization 65537 / (2 * d)) + 1) := by linarith
      dsimp only [k]
      conv_lhs => rw [heq]
      exact Nat.mul_div_cancel_left _ hd0
    rw [hdiv]
    linarith
  have hnot_pk : ¬ p ∣ k := fun hpk => hnd (he_eq ▸ dvd_mul_of_dvd_right hpk d)
  have hnot_base : ¬ p ∣ 65537 ^ d := fun hpb =>
    hp.not_dvd_one ((Nat.dvd_add_iff_right hpb).mpr hd1)
  have hlte := padicValNat.pow_add_pow (x := 65537 ^ d) (y := 1)
    (hp.odd_of_ne_two hp2) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat p (65537 ^ d + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat p (65537 ^ d + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp (by simpa using hd1)
    have hlt2 : ¬ 2 ≤ padicValNat p (65537 ^ d + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hnot_pk
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization p = 1 := by
    rw [Nat.factorization_def _ hp, add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact hnot2
  have hpterm : (1 + p ^ n.factorization p).factorization p = 0 :=
    factorization_one_add_pow_self_zero hp (fact_pos hppf)
  have hsum := factorization_two_mul_sum h hp hp2
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have hp_in2 : p ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨hp65, Finset.mem_erase.mpr ⟨hp2, hppf⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ hp_in2] at hsum
  rw [h2term, h65term, hpterm, zero_add, zero_add] at hsum
  set rem := ((n.primeFactors.erase 2).erase 65537).erase p
  have hrem_ne : ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization p ≠ 0 := by omega
  obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_ne
  have hr_p : r ≠ p := Finset.ne_of_mem_erase hr
  have hr2 := Finset.mem_of_mem_erase hr
  have hr_65 : r ≠ 65537 := Finset.ne_of_mem_erase hr2
  have hr1 := Finset.mem_of_mem_erase hr2
  have hr_2 : r ≠ 2 := Finset.ne_of_mem_erase hr1
  have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr1
  exact ⟨r, hrpf, hr_2, hr_p, hr_65, Nat.dvd_of_factorization_pos hrpos⟩

lemma dvd_pow_add_one_lift {b d e p : ℕ} (_hd0 : 0 < d) (he_mod : e % (2 * d) = d)
    (hpow : (b : ZMod p) ^ d + 1 = 0) : p ∣ b ^ e + 1 := by
  have hd1 : p ∣ b ^ d + 1 := by
    apply (ZMod.natCast_eq_zero_iff (b ^ d + 1) p).mp
    push_cast
    exact hpow
  have h1 := Nat.div_add_mod e (2 * d)
  rw [he_mod] at h1
  set k := 2 * (e / (2 * d)) + 1
  have hodd : Odd k := ⟨e / (2 * d), rfl⟩
  have heq : e = d * k := by dsimp only [k]; linarith
  have hlift := hodd.nat_add_dvd_pow_add_pow (b ^ d) 1
  rw [one_pow, ← pow_mul, ← heq] at hlift
  exact hd1.trans hlift

lemma mem_S_from_65537_pow {n p d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h65pf : 65537 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hd0 : 0 < d) (he_mod : n.factorization 65537 % (2 * d) = d)
    (hpow : (65537 : ZMod p) ^ d + 1 = 0) : p ∈ S := by
  have hdp : p ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  have hdn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h65pf hdp)
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev := hEven p hpf hp3
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma dvd_n_from_65537_pow {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h65pf : 65537 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hd0 : 0 < d) (he_mod : n.factorization 65537 % (2 * d) = d)
    (hpow : (65537 : ZMod p) ^ d + 1 = 0) : p ∣ n := by
  have hdp : p ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h65pf hdp)

lemma not_dvd_two_pow_add_one_mod {a p d : ℕ} (hd : d ∣ a)
    (hpow : (2 : ZMod p) ^ d = 1) (hp2 : p ≠ 2) (hp : p.Prime) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hdiv
  obtain ⟨k, rfl⟩ := hd
  have h0 : ((2 ^ (d * k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at h0
  rw [pow_mul, hpow, one_pow] at h0
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = 0 := h0
  have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)

lemma companion_65537_pow_two {n t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h65pf : 65537 ∈ n.primeFactors)
    (_ht : 4 ≤ t) (hu : Odd u) (he : n.factorization 65537 = 2 ^ t * u) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 := by
  have hmod4 : (65537 ^ (2 ^ t) + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  set M := (65537 ^ (2 ^ t) + 1) / 2
  have h2M : 2 * M = 65537 ^ (2 ^ t) + 1 := by omega
  have hModd : M % 2 = 1 := by omega
  have hMgt1 : 1 < M := by
    have h1 : 65537 ^ 1 ≤ 65537 ^ (2 ^ t) :=
      Nat.pow_le_pow_right (by norm_num) (pow_pos (by norm_num : 0 < 2) t)
    omega
  set r := M.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hr2 : r ≠ 2 := fun h2r => by
    have : 2 ∣ M := h2r ▸ hrM
    omega
  have hrd : r ∣ 65537 ^ (2 ^ t) + 1 := hrM.trans ⟨2, by rw [mul_comm, h2M]⟩
  have hr65 : r ≠ 65537 := fun h65r => by
    have hpow : 65537 ∣ 65537 ^ (2 ^ t) := dvd_pow_self 65537 (pow_ne_zero t (by norm_num))
    exact fermat_four_prime.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr (h65r ▸ hrd))
  have hlift : 65537 ^ (2 ^ t) + 1 ∣ 1 + 65537 ^ n.factorization 65537 := by
    have hl := hu.nat_add_dvd_pow_add_pow (65537 ^ (2 ^ t)) 1
    rw [one_pow, ← pow_mul, ← he, add_comm (65537 ^ n.factorization 65537) 1] at hl
    exact hl
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2) (dvd_two_mul_of_src h h65pf (hrd.trans hlift))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩
  let : Fact r.Prime := ⟨hrp⟩
  have hz0 : ((65537 ^ (2 ^ t) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
  push_cast at hz0
  have hneg : (65537 : ZMod r) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hz0
  have hF : (65537 : ZMod r) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have hB : (65537 : ZMod r) ^ (2 ^ t) ≠ 1 := by
    rw [hneg]
    intro hbad
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
        _ = (1 : ZMod r) + (-1 : ZMod r) := congrArg ((1 : ZMod r) + ·) hbad.symm
        _ = 0 := by ring
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h2z))
  have hnz : (65537 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ (by norm_num))] at hF
    exact zero_ne_one hF
  have ho : orderOf (65537 : ZMod r) = 2 ^ (t + 1) := orderOf_eq_prime_pow hB hF
  have hord : 2 ^ (t + 1) ∣ r - 1 := by
    simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz
  exact ⟨r, hrpf, hr2, hr65, hrd, hord⟩

lemma dvd_pow_add_one_of_zmod {b d p : ℕ} (hpow : (b : ZMod p) ^ d + 1 = 0) : p ∣ b ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff (b ^ d + 1) p).mp
  push_cast
  exact hpow

lemma not_sq_dvd_pow_add_one_of_zmod {b d p q c : ℕ} (hq : p ^ 2 = q)
    (hc0 : 0 < c) (hcq : c < q) (hval : (b : ZMod q) ^ d + 1 = (c : ZMod q)) :
    ¬ p ^ 2 ∣ b ^ d + 1 := by
  rw [hq]
  intro hd
  have h0 : ((b ^ d + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  rw [hval] at h0
  have hqd : q ∣ c := (ZMod.natCast_eq_zero_iff c q).mp h0
  have := Nat.le_of_dvd hc0 hqd
  omega

-- Section 5. Main theorem combining all four 2-adic branches of n.factorization 65537.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hCard _ hNo3 ha hSimple hEven _ hParity hEvery ha16 hFer hv1 hqEx => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega), hn0⟩
  have h65pf : 65537 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 65537).mp hFer
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 65537 (by norm_num)).trans hsq, hn0⟩
  have hnd65a : ¬ 65537 ∣ padicValNat 2 n := by
    intro hd
    have hv := fermat_four_source_valuation ha16
    have : Fact (Nat.Prime 65537) := ⟨fermat_four_prime⟩
    have hpos : 1 ≤ padicValNat 65537 (padicValNat 2 n) :=
      (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hd)
    omega
  have hsp : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) :=
    no_three_sparse_sq h hS hNo3 ha
  have he_even : n.factorization 65537 % 2 = 0 := hEven 65537 h65pf (by norm_num)
  have he_pos : 1 ≤ n.factorization 65537 := fact_pos h65pf
  obtain ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv⟩ := hqEx
  have hq2 : q ≠ 2 := by omega
  have hq65 : q ≠ 65537 := fun heq => hqS (heq ▸ hFer)
  have h4cases : n.factorization 65537 % 4 = 2 ∨ n.factorization 65537 % 8 = 4 ∨
      n.factorization 65537 % 16 = 8 ∨ 16 ∣ n.factorization 65537 := by omega
  rcases h4cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: e % 4 = 2
    have h5S : 5 ∈ S := mem_S_from_65537_pow (d := 2) h hS hEven h65pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc1 (by reduce_mod_char)
    have h8681S : 8681 ∈ S := mem_S_from_65537_pow (d := 2) h hS hEven h65pf lprime_8681
      (by norm_num) (by norm_num) (by norm_num) hc1 (by reduce_mod_char)
    have h49477n : 49477 ∣ n := dvd_n_from_65537_pow (d := 2) h h65pf lprime_49477 (by norm_num)
      (by norm_num) hc1 (by reduce_mod_char)
    have hcard3 : 3 ≤ S.card := by
      have hsub : ({5, 8681, 65537} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      simpa using this
    have h5pf : 5 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 5).mp h5S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 5 (by norm_num)).trans hsq, hn0⟩
    have h5even : 2 ∣ n.factorization 5 := Nat.dvd_of_mod_eq_zero (hEven 5 h5pf (by norm_num))
    have h5not2 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_mod (d := 4) (show 4 ∣ padicValNat 2 n by omega) (by reduce_mod_char)
        (by norm_num) (by norm_num)
    have h5sup : ¬ 5 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 2) h (by norm_num) (by norm_num) (by norm_num) h2pf h65pf h5pf
        ((Nat.prime_five.pow_dvd_iff_le_factorization hn0).mp ((hS 5).mp h5S).2.2)
        h5not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 25) (c := 20) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc1 (by norm_num)
    exact (h1 n h S hS hcard3 hsp hNo3 ha hSimple hEven hParity hEvery ha16 hnd65a hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv⟩ hc1 ⟨h5S, h8681S, h49477n, h5even, h5not2⟩ h5sup).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · -- Branch H2: e % 8 = 4
    have h17S : 17 ∈ S := mem_S_from_65537_pow (d := 4) h hS hEven h65pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc2 (by reduce_mod_char)
    have hp4S : 542584411746660593 ∈ S := mem_S_from_65537_pow (d := 4) h hS hEven h65pf
      lprime_542584411746660593 (by norm_num) (by norm_num) (by norm_num) hc2 (by reduce_mod_char)
    have hcard3 : 3 ≤ S.card := by
      have hsub : ({17, 65537, 542584411746660593} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      simpa using this
    have h17pf : 17 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 17).mp h17S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 17 (by norm_num)).trans hsq, hn0⟩
    have h17even : 2 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero (hEven 17 h17pf (by norm_num))
    have h17not2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_mod (d := 8) (show 8 ∣ padicValNat 2 n by omega) (by reduce_mod_char)
        (by norm_num) (by norm_num)
    have h17sup : ¬ 17 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 4) h (by norm_num) (by norm_num) (by norm_num) h2pf h65pf h17pf
        (((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn0).mp ((hS 17).mp h17S).2.2)
        h17not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 289) (c := 153) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc2 (by norm_num)
    have hex : 65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    exact (h2 n h S hS hcard3 hsp hNo3 ha hSimple hEven hParity hEvery ha16 hnd65a hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex⟩ hc2 ⟨h17S, hp4S, h17even, h17not2⟩ h17sup).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · -- Branch H3: e % 16 = 8
    have h257S : 257 ∈ S := mem_S_from_65537_pow (d := 8) h hS hEven h65pf (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have h311S : 311537 ∈ S := mem_S_from_65537_pow (d := 8) h hS hEven h65pf lprime_311537
      (by norm_num) (by norm_num) (by norm_num) hc3 (by reduce_mod_char)
    have hcard4 : 4 ≤ S.card :=
      card_ge_four_of_three_large h257S hFer h311S (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
    have h257pf : 257 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 257).mp h257S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 257 (by norm_num)).trans hsq, hn0⟩
    have h257even : 2 ∣ n.factorization 257 := Nat.dvd_of_mod_eq_zero (hEven 257 h257pf (by norm_num))
    have h257not2 : ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_mod (d := 16) (show 16 ∣ padicValNat 2 n by omega) (by reduce_mod_char)
        (by norm_num) (by norm_num)
    have h257sup : ¬ 257 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 257 ∧ r ≠ 65537 ∧ 257 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 8) h (by norm_num) (by norm_num) (by norm_num) h2pf h65pf h257pf
        (((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn0).mp ((hS 257).mp h257S).2.2)
        h257not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 66049) (c := 2313) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc3 (by norm_num)
    have hex : 65537 ^ 7 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    exact (h3 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha16 hnd65a hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex⟩ hc3 ⟨h257S, h311S, h257even, h257not2⟩ h257sup).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- Branch H4: 16 | e
    have hsmallS : 3 ≤ S.card ∨ 5 ∈ S ∨ 7 ∈ S ∨ 11 ∈ S ∨ 13 ∈ S :=
      card_two_small_prime hS hNo3 hFer hCard hsp
    have he16 : 16 ≤ n.factorization 65537 := Nat.le_of_dvd he_pos hc4
    have hex : 65537 ^ 15 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    have hmod32 : n.factorization 65537 % 64 = 32 → 1409 ∈ S ∧ 3 ≤ S.card := fun hm32 => by
      have h1409S : 1409 ∈ S := mem_S_from_65537_pow (d := 32) h hS hEven h65pf lprime_1409
        (by norm_num) (by norm_num) (by norm_num) hm32 (by reduce_mod_char)
      exact ⟨h1409S, card_ge_three_of_two_large h1409S hFer (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hsp⟩
    have hmod64 : n.factorization 65537 % 128 = 64 → 641 ∈ S ∧ 21377 ∈ S ∧ 2689 ∣ n ∧ 4 ≤ S.card :=
      fun hm64 => by
        have h641S : 641 ∈ S := mem_S_from_65537_pow (d := 64) h hS hEven h65pf (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hm64 (by reduce_mod_char)
        have h21377S : 21377 ∈ S := mem_S_from_65537_pow (d := 64) h hS hEven h65pf lprime_21377
          (by norm_num) (by norm_num) (by norm_num) hm64 (by reduce_mod_char)
        have h2689n : 2689 ∣ n := dvd_n_from_65537_pow (d := 64) h h65pf lprime_2689 (by norm_num)
          (by norm_num) hm64 (by reduce_mod_char)
        have hcard4 := card_ge_four_of_three_large h641S h21377S hFer (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
        exact ⟨h641S, h21377S, h2689n, hcard4⟩
    have hcomp : ∀ t u, 4 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 :=
      fun t u ht hu he => companion_65537_pow_two h h65pf ht hu he
    exact (h4 n h S hS hsmallS hsp hNo3 ha hSimple hEven hParity hEvery ha16 hnd65a hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex⟩ hc4 hmod32 hmod64 hcomp).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2
