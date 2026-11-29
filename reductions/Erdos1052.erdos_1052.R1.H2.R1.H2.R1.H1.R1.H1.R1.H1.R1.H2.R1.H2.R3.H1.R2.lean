import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
Complementary four-way 2-adic reduction on n.factorization 137089 for step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1
(orthogonal to the binary-cofactor split in R1).

Unconditional upgrades proved across all branches:
1. Fermat-6 prime 67280421310721 lies in S; 3 <= S.card <= 44; every z in S satisfies
   3225 <= z; and all 129 primes in [2100, 3225) are eliminated from n, upgrading the
   prime-exclusion window from 2100 to 3225.
2. Binary-exponent exclusions: not 3 | a (via 769 | 2^192+1), not 274177 | a (via
   binomial lifting against not 274177^2 | n), and not 137089 | 2^a + 1 (via order
   2^(64*1071) = 1 mod 137089).
3. Two new 2-adic classes of e = n.factorization 137089 eliminated: e cannot be odd
   (5 | 137089+1 collides with 19+1 = 4*5) and e % 128 != 64 (274177 | 137089^64+1
   collides with 274177 | 2^64+1 against not 274177^2 | n), leaving 8 | e.
4. For Q = 67280421310721: 8 | e_Q, e_Q % 32 != 16, e_Q % 128 != 64, plus odd-multiple
   exclusions when e_Q % 16 = 8 (5, 7, 11) and e_Q % 64 = 32 (3, 25, 43) using the
   upgraded 3225 prime window (2113, 2753).
5. Exhaustive 4-way split of e = n.factorization 137089 into % 16 = 8 (H1), % 64 = 32 (H2),
   % 512 = 256 (H3), and 512 | e (H4), with forced repeated primes, upgraded S.card and
   min-S lower bounds (4 <= S.card and 3777 <= z in H1; 5 <= S.card and 4693 <= z in H2),
   eight new odd-multiple exclusions, and an infinite sharp 2-adic companion family for H4.
-/

-- Credit: @OjusSinghal

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17 (no_div)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.Erdos1052FermatBranch
  (oddPrimeFromPower fromResidue simpleOfNotSquare forbiddenResidue)

-- Section 1. The four surviving 2-adic branches for n.factorization 137089.

def H1 : Prop := ∀ S : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 3777 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (4 ≤ S.card ∧ S.card ≤ 44) ∧
      (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 607 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 274177 ∣ padicValNat 2 n ∧ ¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) ∧
      (274177 ∣ n ∧ ¬ 274177 ^ 2 ∣ n) ∧
      (137089 ∈ S ∧ 67280421310721 ∈ S) ∧
      (8 ∣ n.factorization 137089 ∧ n.factorization 137089 % 32 ≠ 16 ∧
        n.factorization 137089 % 128 ≠ 64 ∧ n.factorization 137089 % 256 ≠ 128) ∧
      (8 ∣ n.factorization 67280421310721 ∧ n.factorization 67280421310721 % 32 ≠ 16 ∧
        n.factorization 67280421310721 % 128 ≠ 64) ∧
      (n.factorization 67280421310721 % 16 = 8 →
        ¬ 5 ∣ n.factorization 67280421310721 ∧ ¬ 7 ∣ n.factorization 67280421310721 ∧
        ¬ 11 ∣ n.factorization 67280421310721) ∧
      (n.factorization 67280421310721 % 64 = 32 →
        ¬ 3 ∣ n.factorization 67280421310721 ∧ ¬ 25 ∣ n.factorization 67280421310721 ∧
        ¬ 43 ∣ n.factorization 67280421310721) ∧
      (n.factorization 137089 % 16 = 8) ∧
      (2794657 ∣ n ∧ (2794657 ∈ S ∨ 1397329 ∈ S)) ∧
      (¬ 3 ∣ n.factorization 137089 ∧ ¬ 7 ∣ n.factorization 137089 ∧
        ¬ 13 ∣ n.factorization 137089 ∧ ¬ 25 ∣ n.factorization 137089 ∧
        ¬ 29 ∣ n.factorization 137089)) → padicValNat 2 n ≤ A

def H2 : Prop := ∀ S : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 4693 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (5 ≤ S.card ∧ S.card ≤ 44) ∧
      (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 607 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 274177 ∣ padicValNat 2 n ∧ ¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) ∧
      (274177 ∣ n ∧ ¬ 274177 ^ 2 ∣ n) ∧
      (137089 ∈ S ∧ 67280421310721 ∈ S) ∧
      (8 ∣ n.factorization 137089 ∧ n.factorization 137089 % 32 ≠ 16 ∧
        n.factorization 137089 % 128 ≠ 64 ∧ n.factorization 137089 % 256 ≠ 128) ∧
      (8 ∣ n.factorization 67280421310721 ∧ n.factorization 67280421310721 % 32 ≠ 16 ∧
        n.factorization 67280421310721 % 128 ≠ 64) ∧
      (n.factorization 67280421310721 % 16 = 8 →
        ¬ 5 ∣ n.factorization 67280421310721 ∧ ¬ 7 ∣ n.factorization 67280421310721 ∧
        ¬ 11 ∣ n.factorization 67280421310721) ∧
      (n.factorization 67280421310721 % 64 = 32 →
        ¬ 3 ∣ n.factorization 67280421310721 ∧ ¬ 25 ∣ n.factorization 67280421310721 ∧
        ¬ 43 ∣ n.factorization 67280421310721) ∧
      (n.factorization 137089 % 64 = 32) ∧
      (85121 ∈ S ∧ 168449 ∈ S) ∧
      (¬ 9 ∣ n.factorization 137089 ∧ ¬ 19 ∣ n.factorization 137089 ∧
        ¬ 25 ∣ n.factorization 137089)) → padicValNat 2 n ≤ A

def H3 : Prop := ∀ S : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 3225 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (3 ≤ S.card ∧ S.card ≤ 44) ∧
      (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 607 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 274177 ∣ padicValNat 2 n ∧ ¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) ∧
      (274177 ∣ n ∧ ¬ 274177 ^ 2 ∣ n) ∧
      (137089 ∈ S ∧ 67280421310721 ∈ S) ∧
      (8 ∣ n.factorization 137089 ∧ n.factorization 137089 % 32 ≠ 16 ∧
        n.factorization 137089 % 128 ≠ 64 ∧ n.factorization 137089 % 256 ≠ 128) ∧
      (8 ∣ n.factorization 67280421310721 ∧ n.factorization 67280421310721 % 32 ≠ 16 ∧
        n.factorization 67280421310721 % 128 ≠ 64) ∧
      (n.factorization 67280421310721 % 16 = 8 →
        ¬ 5 ∣ n.factorization 67280421310721 ∧ ¬ 7 ∣ n.factorization 67280421310721 ∧
        ¬ 11 ∣ n.factorization 67280421310721) ∧
      (n.factorization 67280421310721 % 64 = 32 →
        ¬ 3 ∣ n.factorization 67280421310721 ∧ ¬ 25 ∣ n.factorization 67280421310721 ∧
        ¬ 43 ∣ n.factorization 67280421310721) ∧
      (n.factorization 137089 % 512 = 256) ∧
      (23041 ∈ S)) → padicValNat 2 n ≤ A

def H4 : Prop := ∀ S : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    ((Erdos1052.IsUnitaryPerfect n) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 3225 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
      (3 ≤ S.card ∧ S.card ≤ 44) ∧
      (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 607 ∣ n) ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
      (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) ∧
      (padicValNat 2 n % 128 = 64) ∧
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 274177 ∣ padicValNat 2 n ∧ ¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) ∧
      (274177 ∣ n ∧ ¬ 274177 ^ 2 ∣ n) ∧
      (137089 ∈ S ∧ 67280421310721 ∈ S) ∧
      (8 ∣ n.factorization 137089 ∧ n.factorization 137089 % 32 ≠ 16 ∧
        n.factorization 137089 % 128 ≠ 64 ∧ n.factorization 137089 % 256 ≠ 128) ∧
      (8 ∣ n.factorization 67280421310721 ∧ n.factorization 67280421310721 % 32 ≠ 16 ∧
        n.factorization 67280421310721 % 128 ≠ 64) ∧
      (n.factorization 67280421310721 % 16 = 8 →
        ¬ 5 ∣ n.factorization 67280421310721 ∧ ¬ 7 ∣ n.factorization 67280421310721 ∧
        ¬ 11 ∣ n.factorization 67280421310721) ∧
      (n.factorization 67280421310721 % 64 = 32 →
        ¬ 3 ∣ n.factorization 67280421310721 ∧ ¬ 25 ∣ n.factorization 67280421310721 ∧
        ¬ 43 ∣ n.factorization 67280421310721) ∧
      (512 ∣ n.factorization 137089) ∧
      (n.factorization 137089 % 1024 = 512 → 76801 ∈ S ∧ 4 ≤ S.card) ∧
      (∀ t u, 9 ≤ t → Odd u → n.factorization 137089 = 2 ^ t * u →
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 137089 ∧ q ∣ 137089 ^ (2 ^ t) + 1 ∧
          2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 7) ∣ q - 1)) → padicValNat 2 n ≤ A

-- Section 2. Lucas primality certificates.

lemma lucas_ne_one {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)


theorem lprime_563 : Nat.Prime 563 := by
  refine lucas_primality 563 (2 : ZMod 563) ?_ (fun q hq hd => ?_)
  · rw [show 563 - 1 = 562 from by norm_num]
    reduce_mod_char
  · have e : 563 - 1 = [2 ^ 1, 281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563 - 1) / 2 = 281 from by norm_num]
      exact lucas_ne_one (r := 562) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563 - 1) / 281 = 2 from by norm_num]
      exact lucas_ne_one (r := 4) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_587 : Nat.Prime 587 := by
  refine lucas_primality 587 (2 : ZMod 587) ?_ (fun q hq hd => ?_)
  · rw [show 587 - 1 = 586 from by norm_num]
    reduce_mod_char
  · have e : 587 - 1 = [2 ^ 1, 293 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (587 - 1) / 2 = 293 from by norm_num]
      exact lucas_ne_one (r := 586) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (587 - 1) / 293 = 2 from by norm_num]
      exact lucas_ne_one (r := 4) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_593 : Nat.Prime 593 := by
  refine lucas_primality 593 (3 : ZMod 593) ?_ (fun q hq hd => ?_)
  · rw [show 593 - 1 = 592 from by norm_num]
    reduce_mod_char
  · have e : 593 - 1 = [2 ^ 4, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (593 - 1) / 2 = 296 from by norm_num]
      exact lucas_ne_one (r := 592) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (593 - 1) / 37 = 16 from by norm_num]
      exact lucas_ne_one (r := 258) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_617 : Nat.Prime 617 := by
  refine lucas_primality 617 (3 : ZMod 617) ?_ (fun q hq hd => ?_)
  · rw [show 617 - 1 = 616 from by norm_num]
    reduce_mod_char
  · have e : 617 - 1 = [2 ^ 3, 7 ^ 1, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (617 - 1) / 2 = 308 from by norm_num]
      exact lucas_ne_one (r := 616) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (617 - 1) / 7 = 88 from by norm_num]
      exact lucas_ne_one (r := 420) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (617 - 1) / 11 = 56 from by norm_num]
      exact lucas_ne_one (r := 31) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_677 : Nat.Prime 677 := by
  refine lucas_primality 677 (2 : ZMod 677) ?_ (fun q hq hd => ?_)
  · rw [show 677 - 1 = 676 from by norm_num]
    reduce_mod_char
  · have e : 677 - 1 = [2 ^ 2, 13 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (677 - 1) / 2 = 338 from by norm_num]
      exact lucas_ne_one (r := 676) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (677 - 1) / 13 = 52 from by norm_num]
      exact lucas_ne_one (r := 362) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_683 : Nat.Prime 683 := by
  refine lucas_primality 683 (5 : ZMod 683) ?_ (fun q hq hd => ?_)
  · rw [show 683 - 1 = 682 from by norm_num]
    reduce_mod_char
  · have e : 683 - 1 = [2 ^ 1, 11 ^ 1, 31 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (683 - 1) / 2 = 341 from by norm_num]
      exact lucas_ne_one (r := 682) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (683 - 1) / 11 = 62 from by norm_num]
      exact lucas_ne_one (r := 651) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (683 - 1) / 31 = 22 from by norm_num]
      exact lucas_ne_one (r := 76) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_701 : Nat.Prime 701 := by
  refine lucas_primality 701 (2 : ZMod 701) ?_ (fun q hq hd => ?_)
  · rw [show 701 - 1 = 700 from by norm_num]
    reduce_mod_char
  · have e : 701 - 1 = [2 ^ 2, 5 ^ 2, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701 - 1) / 2 = 350 from by norm_num]
      exact lucas_ne_one (r := 700) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701 - 1) / 5 = 140 from by norm_num]
      exact lucas_ne_one (r := 210) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (701 - 1) / 7 = 100 from by norm_num]
      exact lucas_ne_one (r := 19) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_743 : Nat.Prime 743 := by
  refine lucas_primality 743 (5 : ZMod 743) ?_ (fun q hq hd => ?_)
  · rw [show 743 - 1 = 742 from by norm_num]
    reduce_mod_char
  · have e : 743 - 1 = [2 ^ 1, 7 ^ 1, 53 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (743 - 1) / 2 = 371 from by norm_num]
      exact lucas_ne_one (r := 742) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (743 - 1) / 7 = 106 from by norm_num]
      exact lucas_ne_one (r := 433) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (743 - 1) / 53 = 14 from by norm_num]
      exact lucas_ne_one (r := 212) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_797 : Nat.Prime 797 := by
  refine lucas_primality 797 (2 : ZMod 797) ?_ (fun q hq hd => ?_)
  · rw [show 797 - 1 = 796 from by norm_num]
    reduce_mod_char
  · have e : 797 - 1 = [2 ^ 2, 199 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (797 - 1) / 2 = 398 from by norm_num]
      exact lucas_ne_one (r := 796) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (797 - 1) / 199 = 4 from by norm_num]
      exact lucas_ne_one (r := 16) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1069 : Nat.Prime 1069 := by
  refine lucas_primality 1069 (6 : ZMod 1069) ?_ (fun q hq hd => ?_)
  · rw [show 1069 - 1 = 1068 from by norm_num]
    reduce_mod_char
  · have e : 1069 - 1 = [2 ^ 2, 3 ^ 1, 89 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069 - 1) / 2 = 534 from by norm_num]
      exact lucas_ne_one (r := 1068) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069 - 1) / 3 = 356 from by norm_num]
      exact lucas_ne_one (r := 86) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1069 - 1) / 89 = 12 from by norm_num]
      exact lucas_ne_one (r := 85) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1171 : Nat.Prime 1171 := by
  refine lucas_primality 1171 (2 : ZMod 1171) ?_ (fun q hq hd => ?_)
  · rw [show 1171 - 1 = 1170 from by norm_num]
    reduce_mod_char
  · have e : 1171 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1171 - 1) / 2 = 585 from by norm_num]
      exact lucas_ne_one (r := 1170) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1171 - 1) / 3 = 390 from by norm_num]
      exact lucas_ne_one (r := 420) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1171 - 1) / 5 = 234 from by norm_num]
      exact lucas_ne_one (r := 70) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1171 - 1) / 13 = 90 from by norm_num]
      exact lucas_ne_one (r := 166) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1237 : Nat.Prime 1237 := by
  refine lucas_primality 1237 (2 : ZMod 1237) ?_ (fun q hq hd => ?_)
  · rw [show 1237 - 1 = 1236 from by norm_num]
    reduce_mod_char
  · have e : 1237 - 1 = [2 ^ 2, 3 ^ 1, 103 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1237 - 1) / 2 = 618 from by norm_num]
      exact lucas_ne_one (r := 1236) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1237 - 1) / 3 = 412 from by norm_num]
      exact lucas_ne_one (r := 300) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1237 - 1) / 103 = 12 from by norm_num]
      exact lucas_ne_one (r := 385) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1279 : Nat.Prime 1279 := by
  refine lucas_primality 1279 (3 : ZMod 1279) ?_ (fun q hq hd => ?_)
  · rw [show 1279 - 1 = 1278 from by norm_num]
    reduce_mod_char
  · have e : 1279 - 1 = [2 ^ 1, 3 ^ 2, 71 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1279 - 1) / 2 = 639 from by norm_num]
      exact lucas_ne_one (r := 1278) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1279 - 1) / 3 = 426 from by norm_num]
      exact lucas_ne_one (r := 774) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1279 - 1) / 71 = 18 from by norm_num]
      exact lucas_ne_one (r := 1157) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1297 : Nat.Prime 1297 := by
  refine lucas_primality 1297 (10 : ZMod 1297) ?_ (fun q hq hd => ?_)
  · rw [show 1297 - 1 = 1296 from by norm_num]
    reduce_mod_char
  · have e : 1297 - 1 = [2 ^ 4, 3 ^ 4].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1297 - 1) / 2 = 648 from by norm_num]
      exact lucas_ne_one (r := 1296) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1297 - 1) / 3 = 432 from by norm_num]
      exact lucas_ne_one (r := 365) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1399 : Nat.Prime 1399 := by
  refine lucas_primality 1399 (13 : ZMod 1399) ?_ (fun q hq hd => ?_)
  · rw [show 1399 - 1 = 1398 from by norm_num]
    reduce_mod_char
  · have e : 1399 - 1 = [2 ^ 1, 3 ^ 1, 233 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1399 - 1) / 2 = 699 from by norm_num]
      exact lucas_ne_one (r := 1398) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1399 - 1) / 3 = 466 from by norm_num]
      exact lucas_ne_one (r := 1008) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1399 - 1) / 233 = 6 from by norm_num]
      exact lucas_ne_one (r := 259) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1429 : Nat.Prime 1429 := by
  refine lucas_primality 1429 (6 : ZMod 1429) ?_ (fun q hq hd => ?_)
  · rw [show 1429 - 1 = 1428 from by norm_num]
    reduce_mod_char
  · have e : 1429 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1429 - 1) / 2 = 714 from by norm_num]
      exact lucas_ne_one (r := 1428) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1429 - 1) / 3 = 476 from by norm_num]
      exact lucas_ne_one (r := 664) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1429 - 1) / 7 = 204 from by norm_num]
      exact lucas_ne_one (r := 792) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1429 - 1) / 17 = 84 from by norm_num]
      exact lucas_ne_one (r := 1294) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1459 : Nat.Prime 1459 := by
  refine lucas_primality 1459 (3 : ZMod 1459) ?_ (fun q hq hd => ?_)
  · rw [show 1459 - 1 = 1458 from by norm_num]
    reduce_mod_char
  · have e : 1459 - 1 = [2 ^ 1, 3 ^ 6].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1459 - 1) / 2 = 729 from by norm_num]
      exact lucas_ne_one (r := 1458) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1459 - 1) / 3 = 486 from by norm_num]
      exact lucas_ne_one (r := 339) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1531 : Nat.Prime 1531 := by
  refine lucas_primality 1531 (2 : ZMod 1531) ?_ (fun q hq hd => ?_)
  · rw [show 1531 - 1 = 1530 from by norm_num]
    reduce_mod_char
  · have e : 1531 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1531 - 1) / 2 = 765 from by norm_num]
      exact lucas_ne_one (r := 1530) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1531 - 1) / 3 = 510 from by norm_num]
      exact lucas_ne_one (r := 884) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1531 - 1) / 5 = 306 from by norm_num]
      exact lucas_ne_one (r := 225) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1531 - 1) / 17 = 90 from by norm_num]
      exact lucas_ne_one (r := 502) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1609 : Nat.Prime 1609 := by
  refine lucas_primality 1609 (7 : ZMod 1609) ?_ (fun q hq hd => ?_)
  · rw [show 1609 - 1 = 1608 from by norm_num]
    reduce_mod_char
  · have e : 1609 - 1 = [2 ^ 3, 3 ^ 1, 67 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1609 - 1) / 2 = 804 from by norm_num]
      exact lucas_ne_one (r := 1608) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1609 - 1) / 3 = 536 from by norm_num]
      exact lucas_ne_one (r := 250) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1609 - 1) / 67 = 24 from by norm_num]
      exact lucas_ne_one (r := 1141) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_577 : Nat.Prime 577 := by
  refine lucas_primality 577 (5 : ZMod 577) ?_ (fun q hq hd => ?_)
  · rw [show 577 - 1 = 576 from by norm_num]
    reduce_mod_char
  · have e : 577 - 1 = [2 ^ 6, 3 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (577 - 1) / 2 = 288 from by norm_num]
      exact lucas_ne_one (r := 576) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (577 - 1) / 3 = 192 from by norm_num]
      exact lucas_ne_one (r := 363) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_769 : Nat.Prime 769 := by
  refine lucas_primality 769 (11 : ZMod 769) ?_ (fun q hq hd => ?_)
  · rw [show 769 - 1 = 768 from by norm_num]
    reduce_mod_char
  · have e : 769 - 1 = [2 ^ 8, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (769 - 1) / 2 = 384 from by norm_num]
      exact lucas_ne_one (r := 768) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (769 - 1) / 3 = 256 from by norm_num]
      exact lucas_ne_one (r := 360) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_929 : Nat.Prime 929 := by
  refine lucas_primality 929 (3 : ZMod 929) ?_ (fun q hq hd => ?_)
  · rw [show 929 - 1 = 928 from by norm_num]
    reduce_mod_char
  · have e : 929 - 1 = [2 ^ 5, 29 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (929 - 1) / 2 = 464 from by norm_num]
      exact lucas_ne_one (r := 928) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (929 - 1) / 29 = 32 from by norm_num]
      exact lucas_ne_one (r := 347) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1217 : Nat.Prime 1217 := by
  refine lucas_primality 1217 (3 : ZMod 1217) ?_ (fun q hq hd => ?_)
  · rw [show 1217 - 1 = 1216 from by norm_num]
    reduce_mod_char
  · have e : 1217 - 1 = [2 ^ 6, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1217 - 1) / 2 = 608 from by norm_num]
      exact lucas_ne_one (r := 1216) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1217 - 1) / 19 = 64 from by norm_num]
      exact lucas_ne_one (r := 478) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1249 : Nat.Prime 1249 := by
  refine lucas_primality 1249 (7 : ZMod 1249) ?_ (fun q hq hd => ?_)
  · rw [show 1249 - 1 = 1248 from by norm_num]
    reduce_mod_char
  · have e : 1249 - 1 = [2 ^ 5, 3 ^ 1, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1249 - 1) / 2 = 624 from by norm_num]
      exact lucas_ne_one (r := 1248) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1249 - 1) / 3 = 416 from by norm_num]
      exact lucas_ne_one (r := 1155) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1249 - 1) / 13 = 96 from by norm_num]
      exact lucas_ne_one (r := 994) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1601 : Nat.Prime 1601 := by
  refine lucas_primality 1601 (3 : ZMod 1601) ?_ (fun q hq hd => ?_)
  · rw [show 1601 - 1 = 1600 from by norm_num]
    reduce_mod_char
  · have e : 1601 - 1 = [2 ^ 6, 5 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1601 - 1) / 2 = 800 from by norm_num]
      exact lucas_ne_one (r := 1600) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1601 - 1) / 5 = 320 from by norm_num]
      exact lucas_ne_one (r := 442) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_2113 : Nat.Prime 2113 := by
  refine lucas_primality 2113 (5 : ZMod 2113) ?_ (fun q hq hd => ?_)
  · rw [show 2113 - 1 = 2112 from by norm_num]
    reduce_mod_char
  · have e : 2113 - 1 = [2 ^ 6, 3 ^ 1, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2113 - 1) / 2 = 1056 from by norm_num]
      exact lucas_ne_one (r := 2112) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2113 - 1) / 3 = 704 from by norm_num]
      exact lucas_ne_one (r := 1674) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2113 - 1) / 11 = 192 from by norm_num]
      exact lucas_ne_one (r := 1089) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_2753 : Nat.Prime 2753 := by
  refine lucas_primality 2753 (3 : ZMod 2753) ?_ (fun q hq hd => ?_)
  · rw [show 2753 - 1 = 2752 from by norm_num]
    reduce_mod_char
  · have e : 2753 - 1 = [2 ^ 6, 43 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2753 - 1) / 2 = 1376 from by norm_num]
      exact lucas_ne_one (r := 2752) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2753 - 1) / 43 = 64 from by norm_num]
      exact lucas_ne_one (r := 1435) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_23041 : Nat.Prime 23041 := by
  refine lucas_primality 23041 (11 : ZMod 23041) ?_ (fun q hq hd => ?_)
  · rw [show 23041 - 1 = 23040 from by norm_num]
    reduce_mod_char
  · have e : 23041 - 1 = [2 ^ 9, 3 ^ 2, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23041 - 1) / 2 = 11520 from by norm_num]
      exact lucas_ne_one (r := 23040) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23041 - 1) / 3 = 7680 from by norm_num]
      exact lucas_ne_one (r := 18959) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23041 - 1) / 5 = 4608 from by norm_num]
      exact lucas_ne_one (r := 10615) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_76801 : Nat.Prime 76801 := by
  refine lucas_primality 76801 (17 : ZMod 76801) ?_ (fun q hq hd => ?_)
  · rw [show 76801 - 1 = 76800 from by norm_num]
    reduce_mod_char
  · have e : 76801 - 1 = [2 ^ 10, 3 ^ 1, 5 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76801 - 1) / 2 = 38400 from by norm_num]
      exact lucas_ne_one (r := 76800) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76801 - 1) / 3 = 25600 from by norm_num]
      exact lucas_ne_one (r := 38160) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76801 - 1) / 5 = 15360 from by norm_num]
      exact lucas_ne_one (r := 68318) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_85121 : Nat.Prime 85121 := by
  refine lucas_primality 85121 (6 : ZMod 85121) ?_ (fun q hq hd => ?_)
  · rw [show 85121 - 1 = 85120 from by norm_num]
    reduce_mod_char
  · have e : 85121 - 1 = [2 ^ 7, 5 ^ 1, 7 ^ 1, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85121 - 1) / 2 = 42560 from by norm_num]
      exact lucas_ne_one (r := 85120) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85121 - 1) / 5 = 17024 from by norm_num]
      exact lucas_ne_one (r := 47495) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85121 - 1) / 7 = 12160 from by norm_num]
      exact lucas_ne_one (r := 50128) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85121 - 1) / 19 = 4480 from by norm_num]
      exact lucas_ne_one (r := 49082) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_137089 : Nat.Prime 137089 := by
  refine lucas_primality 137089 (11 : ZMod 137089) ?_ (fun q hq hd => ?_)
  · rw [show 137089 - 1 = 137088 from by norm_num]
    reduce_mod_char
  · have e : 137089 - 1 = [2 ^ 7, 3 ^ 2, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (137089 - 1) / 2 = 68544 from by norm_num]
      exact lucas_ne_one (r := 137088) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (137089 - 1) / 3 = 45696 from by norm_num]
      exact lucas_ne_one (r := 96315) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (137089 - 1) / 7 = 19584 from by norm_num]
      exact lucas_ne_one (r := 132501) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (137089 - 1) / 17 = 8064 from by norm_num]
      exact lucas_ne_one (r := 27933) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_168449 : Nat.Prime 168449 := by
  refine lucas_primality 168449 (3 : ZMod 168449) ?_ (fun q hq hd => ?_)
  · rw [show 168449 - 1 = 168448 from by norm_num]
    reduce_mod_char
  · have e : 168449 - 1 = [2 ^ 9, 7 ^ 1, 47 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (168449 - 1) / 2 = 84224 from by norm_num]
      exact lucas_ne_one (r := 168448) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (168449 - 1) / 7 = 24064 from by norm_num]
      exact lucas_ne_one (r := 165307) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (168449 - 1) / 47 = 3584 from by norm_num]
      exact lucas_ne_one (r := 21491) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · rw [show 274177 - 1 = 274176 from by norm_num]
    reduce_mod_char
  · have e : 274177 - 1 = [2 ^ 8, 3 ^ 2, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 2 = 137088 from by norm_num]
      exact lucas_ne_one (r := 274176) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 3 = 91392 from by norm_num]
      exact lucas_ne_one (r := 135453) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 7 = 39168 from by norm_num]
      exact lucas_ne_one (r := 2009) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 17 = 16128 from by norm_num]
      exact lucas_ne_one (r := 216812) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_1397329 : Nat.Prime 1397329 := by
  refine lucas_primality 1397329 (7 : ZMod 1397329) ?_ (fun q hq hd => ?_)
  · rw [show 1397329 - 1 = 1397328 from by norm_num]
    reduce_mod_char
  · have e : 1397329 - 1 = [2 ^ 4, 3 ^ 1, 43 ^ 1, 677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 2 = 698664 from by norm_num]
      exact lucas_ne_one (r := 1397328) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 3 = 465776 from by norm_num]
      exact lucas_ne_one (r := 1364805) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 43 = 32496 from by norm_num]
      exact lucas_ne_one (r := 593408) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_677).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 677 = 2064 from by norm_num]
      exact lucas_ne_one (r := 1357754) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_2794657 : Nat.Prime 2794657 := by
  refine lucas_primality 2794657 (7 : ZMod 2794657) ?_ (fun q hq hd => ?_)
  · rw [show 2794657 - 1 = 2794656 from by norm_num]
    reduce_mod_char
  · have e : 2794657 - 1 = [2 ^ 5, 3 ^ 1, 43 ^ 1, 677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 2 = 1397328 from by norm_num]
      exact lucas_ne_one (r := 2794656) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 3 = 931552 from by norm_num]
      exact lucas_ne_one (r := 539733) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 43 = 64992 from by norm_num]
      exact lucas_ne_one (r := 1375920) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_677).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 677 = 4128 from by norm_num]
      exact lucas_ne_one (r := 1224559) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_16657 : Nat.Prime 16657 := by
  refine lucas_primality 16657 (5 : ZMod 16657) ?_ (fun q hq hd => ?_)
  · rw [show 16657 - 1 = 16656 from by norm_num]
    reduce_mod_char
  · have e : 16657 - 1 = [2 ^ 4, 3 ^ 1, 347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16657 - 1) / 2 = 8328 from by norm_num]
      exact lucas_ne_one (r := 16656) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16657 - 1) / 3 = 5552 from by norm_num]
      exact lucas_ne_one (r := 9949) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16657 - 1) / 347 = 48 from by norm_num]
      exact lucas_ne_one (r := 14602) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_166571 : Nat.Prime 166571 := by
  refine lucas_primality 166571 (2 : ZMod 166571) ?_ (fun q hq hd => ?_)
  · rw [show 166571 - 1 = 166570 from by norm_num]
    reduce_mod_char
  · have e : 166571 - 1 = [2 ^ 1, 5 ^ 1, 16657 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166571 - 1) / 2 = 83285 from by norm_num]
      exact lucas_ne_one (r := 166570) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166571 - 1) / 5 = 33314 from by norm_num]
      exact lucas_ne_one (r := 36866) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_16657).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166571 - 1) / 16657 = 10 from by norm_num]
      exact lucas_ne_one (r := 1024) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · rw [show 2998279 - 1 = 2998278 from by norm_num]
    reduce_mod_char
  · have e : 2998279 - 1 = [2 ^ 1, 3 ^ 2, 166571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 2 = 1499139 from by norm_num]
      exact lucas_ne_one (r := 2998278) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 3 = 999426 from by norm_num]
      exact lucas_ne_one (r := 2714024) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_166571).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 166571 = 18 from by norm_num]
      exact lucas_ne_one (r := 642498) (by push_cast; reduce_mod_char) (by norm_num)

theorem lprime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      exact lucas_ne_one (r := 67280421310720) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      exact lucas_ne_one (r := 8348471219631) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      exact lucas_ne_one (r := 29801263682154) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      exact lucas_ne_one (r := 65541179653181) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_2998279).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      exact lucas_ne_one (r := 61150258807256) (by push_cast; reduce_mod_char) (by norm_num)


-- Section 3. Modular divisibility, two-source collision, and binomial lifting.

lemma dvd_pow_add_one_zmod {b d p : ℕ} (h : (b : ZMod p) ^ d + 1 = 0) : p ∣ b ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

lemma two_source_sq_dvd {n a b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : a.Prime) (han : a ∣ n) (hb : b.Prime) (hbn : b ∣ n) (hab : a ≠ b)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hda : p ∣ a ^ n.factorization a + 1) (hdb : p ∣ b ^ n.factorization b + 1) :
    p ^ 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have ha_pf : a ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ha, han, hn0⟩
  have hb_pf : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, hn0⟩
  have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod_dvd : (1 + a ^ n.factorization a) * (1 + b ^ n.factorization b) ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    have hpair : ∏ x ∈ ({a, b} : Finset ℕ), (1 + x ^ n.factorization x) =
        (1 + a ^ n.factorization a) * (1 + b ^ n.factorization b) := by
      rw [Finset.prod_pair hab]
    rw [← hpair]
    exact Finset.prod_dvd_prod_of_subset ({a, b} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
  have hmul : p ^ 2 ∣ (1 + a ^ n.factorization a) * (1 + b ^ n.factorization b) := by
    rw [pow_two]
    exact mul_dvd_mul (by rwa [add_comm]) (by rwa [add_comm])
  have hcop : (p ^ 2).Coprime 2 := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left (hmul.trans hprod_dvd)

lemma sq_dvd_one_add_pow_mul {r b d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ b ^ d + 1) : r ^ 2 ∣ b ^ (r * d) + 1 := by
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨k, hk⟩ := hd
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hx : (b : ℤ) ^ d = (r : ℤ) * (k : ℤ) - 1 := by
    have hk' : (b : ℤ) ^ d + 1 = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  rw [mul_comm r d, pow_mul, hx, sub_eq_add_neg, add_pow]
  have hsplit : ∑ m ∈ Finset.range (r + 1), ((r : ℤ) * k) ^ m * (-1) ^ (r - m) * (r.choose m : ℤ) =
      (-1 : ℤ) ^ r + ((r : ℤ) * k) * (-1) ^ (r - 1) * (r : ℤ) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by
    have h1 : r + 1 = (r - 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring_nf
    rw [Nat.choose_one_right]
    ring
  rw [hsplit, hodd.neg_one_pow]
  have hcancel : ((-1 : ℤ) + ((r : ℤ) * k) * (-1) ^ (r - 1) * (r : ℤ) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ)) + 1 =
      (r : ℤ) ^ 2 * (k * (-1) ^ (r - 1)) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by ring
  rw [hcancel]
  apply dvd_add (dvd_mul_right _ _)
  apply Finset.dvd_sum
  intro m _
  have hm : ((r : ℤ) * k) ^ (m + 2) = (r : ℤ) ^ 2 * ((r : ℤ) ^ m * (k : ℤ) ^ (m + 2)) := by
    rw [mul_pow, pow_add]; ring
  rw [hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma not_dvd_two_pow_add_one_137089 {a : ℕ} (h64 : 64 ∣ a) : ¬ 137089 ∣ 2 ^ a + 1 := by
  intro hd
  have h1 : ((2 : ZMod 137089) ^ 64) ^ 1071 = 1 := by reduce_mod_char
  obtain ⟨k, rfl⟩ := h64
  have hneg : (2 : ZMod 137089) ^ (64 * k) = -1 := by
    have h0 : ((2 ^ (64 * k) + 1 : ℕ) : ZMod 137089) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hodd : Odd (1071 : ℕ) := ⟨535, by norm_num⟩
  have hL : ((2 : ZMod 137089) ^ (64 * k)) ^ 1071 = -1 := by rw [hneg, hodd.neg_one_pow]
  have hR : ((2 : ZMod 137089) ^ (64 * k)) ^ 1071 = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, h1, one_pow]
  have hbad : (-1 : ZMod 137089) = 1 := hL.symm.trans hR
  have h2 : ((2 : ℕ) : ZMod 137089) = 0 := by
    calc ((2 : ℕ) : ZMod 137089) = (1 : ZMod 137089) + 1 := by norm_num
      _ = (1 : ZMod 137089) + (-1 : ZMod 137089) := congrArg ((1 : ZMod 137089) + ·) hbad.symm
      _ = 0 := by ring
  have h2dvd : 137089 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 137089).mp h2
  omega

lemma not_dvd_274177_v2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha128 : padicValNat 2 n % 128 = 64) (hnot274 : ¬ 274177 ^ 2 ∣ n) :
    ¬ 274177 ∣ padicValNat 2 n := by
  intro hd
  have hm_odd : Odd (padicValNat 2 n / 64) := Nat.odd_iff.mpr (by omega)
  have hm_eq : padicValNat 2 n = 64 * (padicValNat 2 n / 64) := by omega
  have hcop : (274177 : ℕ).Coprime 64 :=
    ((Nat.coprime_primes lprime_274177 Nat.prime_two).mpr (by norm_num)).pow_right 6
  have hdm : 274177 ∣ padicValNat 2 n / 64 := hcop.dvd_of_dvd_mul_left (hm_eq ▸ hd)
  obtain ⟨k, hk⟩ := hdm
  have hk_odd : Odd k := (Nat.odd_mul.mp (hk ▸ hm_odd)).2
  have ha_eq : padicValNat 2 n = (274177 * 64) * k := by rw [hm_eq, hk]; ring
  have hsq : 274177 ^ 2 ∣ 2 ^ (274177 * 64) + 1 :=
    sq_dvd_one_add_pow_mul lprime_274177 (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hlift : 2 ^ (274177 * 64) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hd1 := hk_odd.nat_add_dvd_pow_add_pow (2 ^ (274177 * 64)) 1
    rw [one_pow, ← pow_mul, ← ha_eq] at hd1
    exact hd1
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero h.2.ne').mpr (by omega), h.2.ne'⟩
  have hfac : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2pf
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hfac
  have hcop2 : (274177 ^ 2).Coprime 2 :=
    ((Nat.coprime_primes lprime_274177 Nat.prime_two).mpr (by norm_num)).pow_left 2
  exact hnot274 (hcop2.dvd_of_dvd_mul_left ((hsq.trans hlift).trans hfac))

-- Section 4. Support cardinality bounds, admissibility z-floors, and the [2100, 3225) prime sieve.

lemma card_le_44 {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (show 48 ≤ S.card + 3 by omega)
  let v := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) - 1
  have base (z) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
  have pos (z) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith [base z hz]
  have eq (z) (hz : z ∈ S) : v z = ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne']
    ring
  have nonneg (z) (hz : z ∈ S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z ∈ S) : 1 + 5 / (z : ℚ) ≤ 1 + (5 / 48) * v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc 5 / (z : ℚ) ≤ 5 / ((z : ℚ) - 2 - (S.card : ℚ)) :=
          div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
            have h0 : (0 : ℚ) ≤ S.card := by positivity
            linarith only [h0])
      _ ≤ 5 / 48 * ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)) :=
          div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s := S) (fun z (_ : z ∈ S) => (show (0 : ℚ) ≤ 1 + 5 / (z : ℚ) by positivity)) each
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le S v (5 / 48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z ∈ S, (1 + v z)) = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]

lemma card_gt_of_thick_subset {S T : Finset ℕ} (hTS : T ⊆ S)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hle : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) : T.card + 1 ≤ S.card := by
  by_contra! hlt
  have hle_card : S.card ≤ T.card := by omega
  have heq : T = S := Finset.eq_of_subset_of_card_le hTS hle_card
  rw [heq] at hle
  linarith

lemma adm_term_ge_one {S : Finset ℕ} (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    {z : ℕ} (hz : z ∈ S) : 1 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
  have hq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
  have hpos : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
  rw [le_div_iff₀ hpos]
  have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  linarith

lemma adm_sub_prod_le {S T : Finset ℕ} (hTS : T ⊆ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 :=
  (Finset.prod_le_prod_of_subset_of_one_le hTS
    (fun _ hz => zero_le_one.trans (adm_term_ge_one hsize (hTS hz)))
    (fun _ hz _ => adm_term_ge_one hsize hz)).trans hadm

lemma adm_term_mono_card {z k1 k2 : ℕ} (hk : k1 ≤ k2) (hsize : k2 + 3 ≤ z) :
    ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k1 : ℚ)) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k2 : ℚ)) := by
  have hq : (k2 : ℚ) + 3 ≤ z := by exact_mod_cast hsize
  have hkq : (k1 : ℚ) ≤ k2 := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

lemma min_z_3225 {S : Finset ℕ} (hcard : 3 ≤ S.card) (h137 : 137089 ∈ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 3225 ≤ z := by
  intro z hz
  by_cases heq : z = 137089
  · omega
  have hsub : ({z, 137089} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hp := adm_sub_prod_le hsub hsize hadm
  rw [Finset.prod_pair heq] at hp
  have hm1 := adm_term_mono_card hcard (hsize z hz)
  have hm2 := adm_term_mono_card hcard (hsize 137089 h137)
  have hmul : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (3 : ℕ))) *
      (((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (3 : ℕ))) ≤ 2101 / 2097 :=
    (mul_le_mul hm1 hm2 (by norm_num) (zero_le_one.trans (adm_term_ge_one hsize hz))).trans hp
  have h1 : ((z : ℚ) + 1) / ((z : ℚ) - 5) ≤ (2101 / 2097 : ℚ) / (137090 / 137084 : ℚ) := by
    have hnorm : ((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (3 : ℕ)) = 137090 / 137084 := by norm_num
    have hden : (z : ℚ) - 2 - (3 : ℕ) = (z : ℚ) - 5 := by push_cast; ring
    rw [hnorm, hden] at hmul
    exact (le_div_iff₀ (by norm_num)).mpr hmul
  have hden_pos : (0 : ℚ) < (z : ℚ) - 5 := by
    have : (6 : ℚ) ≤ z := by exact_mod_cast (show 6 ≤ z by have := hsize z hz; omega)
    linarith
  rw [div_le_iff₀ hden_pos] at h1
  have hz_rat : (3224 : ℚ) < z := by linarith
  have hz_nat : 3224 < z := by exact_mod_cast hz_rat
  omega

lemma min_z_3777 {S : Finset ℕ} (hcard : 4 ≤ S.card) (h137 : 137089 ∈ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 3777 ≤ z := by
  intro z hz
  by_cases heq : z = 137089
  · omega
  have hsub : ({z, 137089} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hp := adm_sub_prod_le hsub hsize hadm
  rw [Finset.prod_pair heq] at hp
  have hm1 := adm_term_mono_card hcard (hsize z hz)
  have hm2 := adm_term_mono_card hcard (hsize 137089 h137)
  have hmul : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (4 : ℕ))) *
      (((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (4 : ℕ))) ≤ 2101 / 2097 :=
    (mul_le_mul hm1 hm2 (by norm_num) (zero_le_one.trans (adm_term_ge_one hsize hz))).trans hp
  have h1 : ((z : ℚ) + 1) / ((z : ℚ) - 6) ≤ (2101 / 2097 : ℚ) / (137090 / 137083 : ℚ) := by
    have hnorm : ((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (4 : ℕ)) = 137090 / 137083 := by norm_num
    have hden : (z : ℚ) - 2 - (4 : ℕ) = (z : ℚ) - 6 := by push_cast; ring
    rw [hnorm, hden] at hmul
    exact (le_div_iff₀ (by norm_num)).mpr hmul
  have hden_pos : (0 : ℚ) < (z : ℚ) - 6 := by
    have : (7 : ℚ) ≤ z := by exact_mod_cast (show 7 ≤ z by have := hsize z hz; omega)
    linarith
  rw [div_le_iff₀ hden_pos] at h1
  have hz_rat : (3776 : ℚ) < z := by linarith
  have hz_nat : 3776 < z := by exact_mod_cast hz_rat
  omega

lemma min_z_4693 {S : Finset ℕ} (hcard : 5 ≤ S.card)
    (h85 : 85121 ∈ S) (h137 : 137089 ∈ S) (h168 : 168449 ∈ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 4693 ≤ z := by
  intro z hz
  by_cases h1 : z = 85121
  · omega
  by_cases h2 : z = 137089
  · omega
  by_cases h3 : z = 168449
  · omega
  have hsub : ({z, 85121, 137089, 168449} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hp := adm_sub_prod_le hsub hsize hadm
  rw [Finset.prod_insert (by simp [h1, h2, h3]),
      Finset.prod_insert (by norm_num),
      Finset.prod_pair (by norm_num)] at hp
  have hm0 := adm_term_mono_card hcard (hsize z hz)
  have hm1 := adm_term_mono_card hcard (hsize 85121 h85)
  have hm2 := adm_term_mono_card hcard (hsize 137089 h137)
  have hm3 := adm_term_mono_card hcard (hsize 168449 h168)
  have hnn0 : 0 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (5 : ℕ)) := by
    have : (8 : ℚ) ≤ z := by exact_mod_cast (show 8 ≤ z by have := hsize z hz; omega)
    exact div_nonneg (by positivity) (by push_cast; linarith)
  have h12 : (((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (5 : ℕ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (5 : ℕ))) ≤
      (((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (S.card : ℚ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (S.card : ℚ))) :=
    mul_le_mul hm2 hm3 (by norm_num) (zero_le_one.trans (adm_term_ge_one hsize h137))
  have h123 : (((85121 : ℚ) + 1) / ((85121 : ℚ) - 2 - (5 : ℕ))) *
      ((((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (5 : ℕ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (5 : ℕ)))) ≤
      (((85121 : ℚ) + 1) / ((85121 : ℚ) - 2 - (S.card : ℚ))) *
      ((((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (S.card : ℚ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (S.card : ℚ)))) :=
    mul_le_mul hm1 h12 (by norm_num) (zero_le_one.trans (adm_term_ge_one hsize h85))
  have hmul : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (5 : ℕ))) *
      ((((85121 : ℚ) + 1) / ((85121 : ℚ) - 2 - (5 : ℕ))) *
      ((((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (5 : ℕ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (5 : ℕ))))) ≤ 2101 / 2097 :=
    (mul_le_mul hm0 h123 (by norm_num) (zero_le_one.trans (adm_term_ge_one hsize hz))).trans hp
  have hden : (z : ℚ) - 2 - (5 : ℕ) = (z : ℚ) - 7 := by push_cast; ring
  have hconst : (((85121 : ℚ) + 1) / ((85121 : ℚ) - 2 - (5 : ℕ))) *
      ((((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (5 : ℕ))) *
      (((168449 : ℚ) + 1) / ((168449 : ℚ) - 2 - (5 : ℕ)))) =
      (85122 / 85114) * ((137090 / 137082) * (168450 / 168442)) := by norm_num
  rw [hden, hconst] at hmul
  have hden_pos : (0 : ℚ) < (z : ℚ) - 7 := by
    have : (8 : ℚ) ≤ z := by exact_mod_cast (show 8 ≤ z by have := hsize z hz; omega)
    linarith
  have hbound : ((z : ℚ) + 1) / ((z : ℚ) - 7) ≤
      (2101 / 2097 : ℚ) / ((85122 / 85114) * ((137090 / 137082) * (168450 / 168442))) :=
    (le_div_iff₀ (by norm_num)).mpr hmul
  rw [div_le_iff₀ hden_pos] at hbound
  have hz_rat : (4692 : ℚ) < z := by linarith
  have hz_nat : 4692 < z := by exact_mod_cast hz_rat
  omega

lemma cover_primes_spec {r : ℕ}
    (hr : r ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 67, 149, 167, 173, 313, 331, 349, 563, 587, 593, 617, 677, 683, 701, 743, 797, 1069, 1171, 1237, 1279, 1297, 1399, 1429, 1459, 1531, 1609] : List ℕ)) :
    r.Prime ∧ r < 2100 ∧ r ≠ 2 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨lprime_1609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma window_2100_3225_excluded {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 3225 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 := by
  intro q hqp hqn hqlt
  by_cases hlt : q < 2100
  · exact hsmall q hqp hqn hlt
  exfalso
  have hcov : ∀ k : Fin 1125,
      (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any (fun d => (2100 + k.val) % d == 0)) ||
       ([3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 67, 149, 167, 173, 313, 331, 349, 563, 587, 593, 617, 677, 683, 701, 743, 797, 1069, 1171, 1237, 1279, 1297, 1399, 1429, 1459, 1531, 1609].any (fun r => (2100 + k.val + 1) % r == 0))) = true := by
    decide +kernel
  have hk_lt : q - 2100 < 1125 := by omega
  have hck := hcov ⟨q - 2100, hk_lt⟩
  have hqeq : 2100 + (q - 2100) = q := by omega
  dsimp only at hck
  rw [hqeq] at hck
  rcases Bool.or_eq_true_iff.mp hck with hcomp | hhit
  · obtain ⟨d, hdmem, hdmod⟩ := List.any_eq_true.mp hcomp
    have hddvd : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdmod)
    have hdbounds : 2 ≤ d ∧ d ≤ 53 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hqp.eq_one_or_self_of_dvd d hddvd with h1 | hself <;> omega
  · obtain ⟨r, hrmem, hrmod⟩ := List.any_eq_true.mp hhit
    have hrdvd : r ∣ q + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hrmod)
    obtain ⟨hrp, hrlt, hr2, hr31, hr223, hr607⟩ := cover_primes_spec hrmem
    have hq_not_sq : ¬ q ^ 2 ∣ n := fun hsq => by
      have := hmin q ((hS q).mpr ⟨hqp, by omega, hsq⟩)
      omega
    have hq_simple : n.factorization q = 1 := simpleOfNotSquare h.2.ne' hqp hqn hq_not_sq
    have hr_dvd_pow : r ∣ q ^ n.factorization q + 1 := by rw [hq_simple, pow_one]; exact hrdvd
    have h_not_sq : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 3225 → ¬ p ^ 2 ∣ n :=
      fun p hp hp2 plt hsq => by have := hmin p ((hS p).mpr ⟨hp, hp2, hsq⟩); omega
    by_cases hr3 : r = 3
    · subst r
      have h5s : n.factorization 5 = 1 :=
        simpleOfNotSquare h.2.ne' (by norm_num) h5 (h_not_sq 5 (by norm_num) (by norm_num) (by norm_num))
      exact h_not_sq 3 (by norm_num) (by norm_num) (by norm_num)
        (two_source_sq_dvd h (by norm_num) h5 hqp hqn (by omega) (by norm_num) (by norm_num)
          (by rw [h5s]; norm_num) hr_dvd_pow)
    by_cases hr5 : r = 5
    · subst r
      have h19s : n.factorization 19 = 1 :=
        simpleOfNotSquare h.2.ne' (by norm_num) h19 (h_not_sq 19 (by norm_num) (by norm_num) (by norm_num))
      exact h_not_sq 5 (by norm_num) (by norm_num) (by norm_num)
        (two_source_sq_dvd h (by norm_num) h19 hqp hqn (by omega) (by norm_num) (by norm_num)
          (by rw [h19s]; norm_num) hr_dvd_pow)
    by_cases hr7 : r = 7
    · subst r
      have h223s : n.factorization 223 = 1 :=
        simpleOfNotSquare h.2.ne' (by norm_num) h223 (h_not_sq 223 (by norm_num) (by norm_num) (by norm_num))
      exact h_not_sq 7 (by norm_num) (by norm_num) (by norm_num)
        (two_source_sq_dvd h (by norm_num) h223 hqp hqn (by omega) (by norm_num) (by norm_num)
          (by rw [h223s]; norm_num) hr_dvd_pow)
    by_cases hr19 : r = 19
    · subst r
      have h607s : n.factorization 607 = 1 :=
        simpleOfNotSquare h.2.ne' (by norm_num) h607 (h_not_sq 607 (by norm_num) (by norm_num) (by norm_num))
      exact h_not_sq 19 (by norm_num) (by norm_num) (by norm_num)
        (two_source_sq_dvd h (by norm_num) h607 hqp hqn (by omega) (by norm_num) (by norm_num)
          (by rw [h607s]; norm_num) hr_dvd_pow)
    have hrn : r ∣ n := oddPrimeFromPower h hqp hqn hrp hr2 hr_dvd_pow
    rcases hsmall r hrp hrn hrlt with h2 | h3 | h5' | h7 | h19' | h31 | h223' | h607'
    · exact hr2 h2
    · exact hr3 h3
    · exact hr5 h5'
    · exact hr7 h7
    · exact hr19 h19'
    · exact hr31 h31
    · exact hr223 h223'
    · exact hr607 h607'

-- Section 5. Exact 2-adic companion prime for 137089^(2^t) + 1.

theorem base137089_pow_two_shape (t : ℕ) :
    ∃ w : ℕ, 137089 ^ (2 ^ t) = 1 + 2 ^ (7 + t) * (2 * w + 1) := by
  induction t with
  | zero => exact ⟨535, by norm_num⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 2 ^ (5 + t) * (2 * w + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hw]
    have h1 : 2 ^ (7 + (t + 1)) = 2 * 2 ^ (7 + t) := by
      rw [show 7 + (t + 1) = (7 + t) + 1 by omega, pow_succ, mul_comm]
    have h2 : 2 ^ (7 + t) * 2 ^ (7 + t) = 2 ^ (7 + (t + 1)) * (2 * 2 ^ (5 + t)) := by
      rw [← pow_add, ← pow_succ', ← pow_add]
      congr 1
      omega
    calc (1 + 2 ^ (7 + t) * (2 * w + 1)) ^ 2
        = 1 + 2 * 2 ^ (7 + t) * (2 * w + 1) +
            (2 ^ (7 + t) * 2 ^ (7 + t)) * (2 * w + 1) ^ 2 := by ring
      _ = 1 + 2 ^ (7 + (t + 1)) * (2 * w + 1) +
            2 ^ (7 + (t + 1)) * (2 * 2 ^ (5 + t)) * (2 * w + 1) ^ 2 := by rw [← h1, h2]
      _ = 1 + 2 ^ (7 + (t + 1)) * (2 * (w + 2 ^ (5 + t) * (2 * w + 1) ^ 2) + 1) := by ring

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

theorem base137089_companion (t : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 137089 ∧ q ∣ 137089 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 7) ∣ q - 1 := by
  obtain ⟨w, hw⟩ := base137089_pow_two_shape t
  let f := 1 + 2 ^ (6 + t) * (2 * w + 1)
  have hf_eq : 137089 ^ (2 ^ t) + 1 = 2 * f := by
    rw [hw]
    dsimp [f]
    have hpow : 2 ^ (7 + t) = 2 * 2 ^ (6 + t) := by
      rw [show 7 + t = (6 + t) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    ring
  have hf_ne : f ≠ 0 := by dsimp [f]; positivity
  have hex : ∃ q ∈ f.primeFactorsList, ¬ ∃ k : ℕ, q = 1 + 2 ^ (t + 7) * k := by
    by_contra! hall
    obtain ⟨k, hk⟩ := list_prod_mod_one _ _ hall
    rw [Nat.prod_primeFactorsList hf_ne] at hk
    have hpow : 2 ^ (t + 7) = 2 ^ (6 + t) * 2 := by
      rw [show t + 7 = (6 + t) + 1 by omega, pow_succ]
    have hcancel : 2 ^ (6 + t) * (2 * w + 1) = 2 ^ (6 + t) * (2 * k) := by
      dsimp [f] at hk
      rw [hpow] at hk
      linarith
    have hodd_even := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (6 + t)) hcancel
    omega
  obtain ⟨q, hqmem, hqnot⟩ := hex
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
  have hqf : q ∣ f := Nat.dvd_of_mem_primeFactorsList hqmem
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hf_odd : f % 2 = 1 := by
      dsimp [f]
      have h2d : 2 ∣ 2 ^ (6 + t) := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := h2d
      rw [hm, mul_assoc]
      omega
    have := Nat.mod_eq_zero_of_dvd hqf
    omega
  have hqdvd : q ∣ 137089 ^ (2 ^ t) + 1 := hf_eq.symm ▸ dvd_mul_of_dvd_right hqf 2
  have hq137 : q ≠ 137089 := by
    rintro rfl
    have hpow : 137089 ∣ 137089 ^ (2 ^ t) := dvd_pow_self 137089 (pow_ne_zero t (by norm_num))
    exact lprime_137089.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hqdvd)
  have hnd : ¬ 2 ^ (t + 7) ∣ q - 1 := by
    rintro ⟨k, hk⟩
    apply hqnot
    refine ⟨k, ?_⟩
    have h1 : 1 ≤ q := hqp.one_lt.le
    omega
  exact ⟨q, hqp, hq2, hq137, hqdvd, order_dvd_of_dvd_pow_two_add_one hqp hq2 hqdvd, hnd⟩

-- Section 6. Odd-multiple exclusion helper and arithmetic splits.

lemma odd_mult_excl_pow2 {n b k m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hsq : b ^ 2 ∣ n) (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2)
    (hblocked : ¬ p ∣ n) (hmod : n.factorization b % (2 * 2 ^ k) = 2 ^ k)
    (hpow : (b : ZMod p) ^ (2 ^ k * m) + 1 = 0) : ¬ m ∣ n.factorization b := by
  intro hdm
  have hbn : b ∣ n := (dvd_pow_self _ (by norm_num : (2 : ℕ) ≠ 0)).trans hsq
  have hcop : m.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr hm).pow_right k
  have hd_dvd : 2 ^ k ∣ n.factorization b := by
    have h1 := Nat.div_add_mod (n.factorization b) (2 * 2 ^ k)
    rw [hmod] at h1
    exact ⟨2 * (n.factorization b / (2 * 2 ^ k)) + 1, by linarith⟩
  have hu_odd : Odd (n.factorization b / 2 ^ k) := by
    have h1 := Nat.div_add_mod (n.factorization b) (2 * 2 ^ k)
    rw [hmod] at h1
    have hdiv : n.factorization b / 2 ^ k = 2 * (n.factorization b / (2 * 2 ^ k)) + 1 := by
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      have heq : n.factorization b = 2 ^ k * (2 * (n.factorization b / (2 * 2 ^ k)) + 1) := by linarith
      conv_lhs => rw [heq]
      exact Nat.mul_div_cancel_left _ hpos
    exact ⟨n.factorization b / (2 * 2 ^ k), hdiv⟩
  have hdm' : m ∣ n.factorization b / 2 ^ k := by
    apply hcop.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hd_dvd]
  obtain ⟨r, hr⟩ := hdm'
  have hr_odd : Odd r := (Nat.odd_mul.mp (hr ▸ hu_odd)).2
  have he_eq : n.factorization b = (2 ^ k * m) * r := by
    calc n.factorization b = 2 ^ k * (n.factorization b / 2 ^ k) := (Nat.mul_div_cancel' hd_dvd).symm
      _ = 2 ^ k * (m * r) := by rw [hr]
      _ = (2 ^ k * m) * r := by ring
  have hd1 : p ∣ b ^ (2 ^ k * m) + 1 := dvd_pow_add_one_zmod hpow
  have hd2 : p ∣ b ^ n.factorization b + 1 := by
    rw [he_eq, pow_mul]
    exact hd1.trans (by simpa only [one_pow] using hr_odd.nat_add_dvd_pow_add_pow (b ^ (2 ^ k * m)) 1)
  exact hblocked (oddPrimeFromPower h hb hbn hp hp2 hd2)

lemma dvd_8_of_ev {e : ℕ} (h2 : e % 2 = 0) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4) : 8 ∣ e :=
  ⟨e / 8, by omega⟩

lemma dvd_512_of_classes {e : ℕ} (h8 : 8 ∣ e) (h16 : e % 16 ≠ 8) (h32 : e % 32 ≠ 16)
    (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) (h256 : e % 256 ≠ 128) (h512 : e % 512 ≠ 256) :
    512 ∣ e := ⟨e / 512, by omega⟩

lemma ne_zero_of_mod128 {a : ℕ} (h : a % 128 = 64) : a ≠ 0 := by omega
lemma dvd64_of_mod128 {a : ℕ} (h : a % 128 = 64) : 64 ∣ a := ⟨a / 64, by omega⟩
lemma mod384_of_mod128_dvd3 {a : ℕ} (h1 : a % 128 = 64) (h2 : 3 ∣ a) : a % 384 = 192 := by
  obtain ⟨k, rfl⟩ := h2; omega
lemma mod2_of_ne_zero {e : ℕ} (h : e % 2 ≠ 0) : e % (2 * 1) = 1 := by omega
lemma mod2_of_even {e : ℕ} (h : Even e) : e % 2 = 0 := by rcases h with ⟨m, rfl⟩; omega
lemma not_sq_of_lt128 {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) : ¬ p ^ 2 ∣ n :=
  fun hs => Nat.not_le_of_lt hlt (hadm1 p ((hS p).mpr ⟨hp, hp2, hs⟩)).1

lemma mem_S_of_blocked_succ {n p r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrnot : ¬ r ∣ n) (hrdvd : r ∣ p + 1) : p ∈ S := by
  have hsq : p ^ 2 ∣ n := by
    by_contra hnot
    have hsimp := simpleOfNotSquare h.2.ne' hp hpn hnot
    exact hrnot (oddPrimeFromPower h hp hpn hr hr2 (by rw [hsimp, pow_one]; exact hrdvd))
  exact (hS p).mpr ⟨hp, hp2, hsq⟩

-- Section 7. Main reduction theorem.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3 h4 S
  obtain ⟨A1, hA1⟩ := h1 S
  obtain ⟨A2, hA2⟩ := h2 S
  obtain ⟨A3, hA3⟩ := h3 S
  obtain ⟨A4, hA4⟩ := h4 S
  refine ⟨max A1 (max A2 (max A3 A4)), fun n hP => ?_⟩
  rcases hP with ⟨h, hsq, hS, hadm1, hadm2, h4a, h3n, h5n, h7n, h19n, hN, h16a, h64a, h31n,
    hsmall, h223n, h607n, h48a, hthick, hcard2, ha128, hnot274sq, h137sq, h137_4, h137_8,
    h137_32, h137_256⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsize : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz => (hadm1 z hz).2
  have hEvenS : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hN S Subset.rfl (fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩) hadm2).2
  have h2pf : 2 ∣ n := (dvd_iff_padicValNat_ne_zero hn0).mpr (ne_zero_of_mod128 ha128)
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h137S : 137089 ∈ S := (hS 137089).mpr ⟨lprime_137089, by norm_num, h137sq⟩
  have h137n : 137089 ∣ n := (dvd_pow_self _ (by norm_num : (2 : ℕ) ≠ 0)).trans h137sq
  have h274n : 274177 ∣ n := oddPrimeFromPower h Nat.prime_two h2pf lprime_274177 (by norm_num)
    (by rw [h2fac]; exact fromResidue (d := 64) ha128 (dvd_pow_add_one_zmod (by reduce_mod_char)))
  have hQn : 67280421310721 ∣ n := oddPrimeFromPower h Nat.prime_two h2pf lprime_67280421310721 (by norm_num)
    (by rw [h2fac]; exact fromResidue (d := 64) ha128 (dvd_pow_add_one_zmod (by reduce_mod_char)))
  have h5_not_sq : ¬ 5 ^ 2 ∣ n := not_sq_of_lt128 hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have h3_not_sq : ¬ 3 ^ 2 ∣ n := not_sq_of_lt128 hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have h19_not_sq : ¬ 19 ^ 2 ∣ n := not_sq_of_lt128 hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have hQsq : 67280421310721 ^ 2 ∣ n := by
    by_contra hnot
    have hQs := simpleOfNotSquare hn0 lprime_67280421310721 hQn hnot
    have h5s := simpleOfNotSquare hn0 (by norm_num) h5n h5_not_sq
    exact h3_not_sq (two_source_sq_dvd h (by norm_num) h5n lprime_67280421310721 hQn (by norm_num)
      (by norm_num) (by norm_num) (by rw [h5s]; norm_num) (by rw [hQs]; norm_num))
  have hQS : 67280421310721 ∈ S := (hS 67280421310721).mpr ⟨lprime_67280421310721, by norm_num, hQsq⟩
  have hcard44 : S.card ≤ 44 := card_le_44 hsize hadm2 hthick
  have hcard3 : 3 ≤ S.card := by
    have hsub : ({137089, 67280421310721} : Finset ℕ) ⊆ S := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hle : ∏ z ∈ ({137089, 67280421310721} : Finset ℕ), (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
      rw [Finset.prod_pair (by norm_num)]; norm_num
    have hc := card_gt_of_thick_subset hsub hthick hle
    simpa [Finset.card_pair (by norm_num : (137089 : ℕ) ≠ 67280421310721)] using hc
  have hmin3225 : ∀ z ∈ S, 3225 ≤ z := min_z_3225 hcard3 h137S hsize hadm2
  have hsmall3225 : ∀ q : ℕ, q.Prime → q ∣ n → q < 3225 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 :=
    window_2100_3225_excluded h hS hmin3225 h5n h19n h223n h607n hsmall
  have blocked (p : ℕ) (hp : p.Prime) (hlt : p < 3225)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)) :
      ¬ p ∣ n := fun hd => hne (hsmall3225 p hp hd hlt)
  have hnot3a : ¬ 3 ∣ padicValNat 2 n := fun h3a =>
    blocked 769 lprime_769 (by norm_num) (by norm_num)
      (oddPrimeFromPower h Nat.prime_two h2pf lprime_769 (by norm_num)
        (by rw [h2fac]; exact fromResidue (d := 192) (mod384_of_mod128_dvd3 ha128 h3a) (dvd_pow_add_one_zmod (by reduce_mod_char))))
  have hnot274a : ¬ 274177 ∣ padicValNat 2 n := not_dvd_274177_v2 h ha128 hnot274sq
  have hnot137bin : ¬ 137089 ∣ 2 ^ padicValNat 2 n + 1 :=
    not_dvd_two_pow_add_one_137089 (dvd64_of_mod128 ha128)
  have h137_even : n.factorization 137089 % 2 = 0 := by
    by_contra hodd_mod
    have h19s := simpleOfNotSquare hn0 (by norm_num) h19n h19_not_sq
    exact h5_not_sq (two_source_sq_dvd h (by norm_num) h19n lprime_137089 h137n (by norm_num)
      (by norm_num) (by norm_num) (by rw [h19s]; norm_num)
      (fromResidue (d := 1) (mod2_of_ne_zero hodd_mod) (by norm_num)))
  have h137_dvd8 : 8 ∣ n.factorization 137089 := dvd_8_of_ev h137_even h137_4 h137_8
  have h137_128 : n.factorization 137089 % 128 ≠ 64 := by
    intro hmod64
    exact hnot274sq (two_source_sq_dvd h Nat.prime_two h2pf lprime_137089 h137n (by norm_num)
      lprime_274177 (by norm_num)
      (by rw [h2fac]; exact fromResidue (d := 64) ha128 (dvd_pow_add_one_zmod (by reduce_mod_char)))
      (fromResidue (d := 64) hmod64 (dvd_pow_add_one_zmod (by reduce_mod_char))))
  have hQ_even : n.factorization 67280421310721 % 2 = 0 :=
    mod2_of_even (hEvenS 67280421310721 hQS (by norm_num))
  have hQ_4 : n.factorization 67280421310721 % 4 ≠ 2 :=
    forbiddenResidue (d := 2) h lprime_67280421310721 hQsq (by norm_num : Nat.Prime 13) (by norm_num)
      (blocked 13 (by norm_num) (by norm_num) (by norm_num)) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hQ_8 : n.factorization 67280421310721 % 8 ≠ 4 :=
    forbiddenResidue (d := 4) h lprime_67280421310721 hQsq (by norm_num : Nat.Prime 17) (by norm_num)
      (blocked 17 (by norm_num) (by norm_num) (by norm_num)) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hQ_dvd8 : 8 ∣ n.factorization 67280421310721 := dvd_8_of_ev hQ_even hQ_4 hQ_8
  have hQ_32 : n.factorization 67280421310721 % 32 ≠ 16 :=
    forbiddenResidue (d := 16) h lprime_67280421310721 hQsq (by norm_num : Nat.Prime 449) (by norm_num)
      (blocked 449 (by norm_num) (by norm_num) (by norm_num)) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hQ_128 : n.factorization 67280421310721 % 128 ≠ 64 :=
    forbiddenResidue (d := 64) h lprime_67280421310721 hQsq (by norm_num : Nat.Prime 257) (by norm_num)
      (blocked 257 (by norm_num) (by norm_num) (by norm_num)) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hQ_mod16 : n.factorization 67280421310721 % 16 = 8 →
      ¬ 5 ∣ n.factorization 67280421310721 ∧ ¬ 7 ∣ n.factorization 67280421310721 ∧
      ¬ 11 ∣ n.factorization 67280421310721 := fun hm =>
    ⟨odd_mult_excl_pow2 (k := 3) (m := 5) h lprime_67280421310721 hQsq ⟨2, by norm_num⟩
       (by norm_num : Nat.Prime 401) (by norm_num) (blocked 401 (by norm_num) (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char),
     odd_mult_excl_pow2 (k := 3) (m := 7) h lprime_67280421310721 hQsq ⟨3, by norm_num⟩
       (by norm_num : Nat.Prime 113) (by norm_num) (blocked 113 (by norm_num) (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char),
     odd_mult_excl_pow2 (k := 3) (m := 11) h lprime_67280421310721 hQsq ⟨5, by norm_num⟩
       lprime_2113 (by norm_num) (blocked 2113 lprime_2113 (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char)⟩
  have hQ_mod64 : n.factorization 67280421310721 % 64 = 32 →
      ¬ 3 ∣ n.factorization 67280421310721 ∧ ¬ 25 ∣ n.factorization 67280421310721 ∧
      ¬ 43 ∣ n.factorization 67280421310721 := fun hm =>
    ⟨odd_mult_excl_pow2 (k := 5) (m := 3) h lprime_67280421310721 hQsq ⟨1, by norm_num⟩
       (by norm_num : Nat.Prime 193) (by norm_num) (blocked 193 (by norm_num) (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char),
     odd_mult_excl_pow2 (k := 5) (m := 25) h lprime_67280421310721 hQsq ⟨12, by norm_num⟩
       lprime_1601 (by norm_num) (blocked 1601 lprime_1601 (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char),
     odd_mult_excl_pow2 (k := 5) (m := 43) h lprime_67280421310721 hQsq ⟨21, by norm_num⟩
       lprime_2753 (by norm_num) (blocked 2753 lprime_2753 (by norm_num) (by norm_num))
       (by simpa using hm) (by reduce_mod_char)⟩
  by_cases he16 : n.factorization 137089 % 16 = 8
  · have h279n : 2794657 ∣ n := oddPrimeFromPower h lprime_137089 h137n lprime_2794657 (by norm_num)
      (fromResidue (d := 8) he16 (dvd_pow_add_one_zmod (by reduce_mod_char)))
    have hdisj : 2794657 ∈ S ∨ 1397329 ∈ S := by
      by_cases h279S : 2794657 ∈ S
      · exact Or.inl h279S
      · right
        have h279_not_sq : ¬ 2794657 ^ 2 ∣ n := fun hs => h279S ((hS 2794657).mpr ⟨lprime_2794657, by norm_num, hs⟩)
        have h279s := simpleOfNotSquare hn0 lprime_2794657 h279n h279_not_sq
        have h139n : 1397329 ∣ n := oddPrimeFromPower h lprime_2794657 h279n lprime_1397329 (by norm_num)
          (by rw [h279s]; norm_num)
        exact mem_S_of_blocked_succ h hS lprime_1397329 (by norm_num) h139n
          (by norm_num : Nat.Prime 11) (by norm_num)
          (blocked 11 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have hcard4 : 4 ≤ S.card := by
      rcases hdisj with h279S | h139S
      · have hsub : ({2794657, 137089, 67280421310721} : Finset ℕ) ⊆ S := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hle : ∏ z ∈ ({2794657, 137089, 67280421310721} : Finset ℕ), (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
          rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]; norm_num
        have hc := card_gt_of_thick_subset hsub hthick hle
        rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)] at hc
        exact hc
      · have hsub : ({1397329, 137089, 67280421310721} : Finset ℕ) ⊆ S := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hle : ∏ z ∈ ({1397329, 137089, 67280421310721} : Finset ℕ), (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
          rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]; norm_num
        have hc := card_gt_of_thick_subset hsub hthick hle
        rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)] at hc
        exact hc
    have hmin3777 : ∀ z ∈ S, 3777 ≤ z := min_z_3777 hcard4 h137S hsize hadm2
    have h137_odd_excl : ¬ 3 ∣ n.factorization 137089 ∧ ¬ 7 ∣ n.factorization 137089 ∧
        ¬ 13 ∣ n.factorization 137089 ∧ ¬ 25 ∣ n.factorization 137089 ∧
        ¬ 29 ∣ n.factorization 137089 :=
      ⟨odd_mult_excl_pow2 (k := 3) (m := 3) h lprime_137089 h137sq ⟨1, by norm_num⟩
         (by norm_num : Nat.Prime 193) (by norm_num) (blocked 193 (by norm_num) (by norm_num) (by norm_num))
         (by simpa using he16) (by reduce_mod_char),
       odd_mult_excl_pow2 (k := 3) (m := 7) h lprime_137089 h137sq ⟨3, by norm_num⟩
         (by norm_num : Nat.Prime 113) (by norm_num) (blocked 113 (by norm_num) (by norm_num) (by norm_num))
         (by simpa using he16) (by reduce_mod_char),
       odd_mult_excl_pow2 (k := 3) (m := 13) h lprime_137089 h137sq ⟨6, by norm_num⟩
         lprime_1249 (by norm_num) (blocked 1249 lprime_1249 (by norm_num) (by norm_num))
         (by simpa using he16) (by reduce_mod_char),
       odd_mult_excl_pow2 (k := 3) (m := 25) h lprime_137089 h137sq ⟨12, by norm_num⟩
         (by norm_num : Nat.Prime 401) (by norm_num) (blocked 401 (by norm_num) (by norm_num) (by norm_num))
         (by simpa using he16) (by reduce_mod_char),
       odd_mult_excl_pow2 (k := 3) (m := 29) h lprime_137089 h137sq ⟨14, by norm_num⟩
         lprime_929 (by norm_num) (blocked 929 lprime_929 (by norm_num) (by norm_num))
         (by simpa using he16) (by reduce_mod_char)⟩
    exact (hA1 n ⟨h, hS, fun z hz => ⟨hmin3777 z hz, hsize z hz⟩, hadm2, hthick, ⟨hcard4, hcard44⟩,
      ⟨h3n, h5n, h7n, h19n, h31n, h223n, h607n⟩, hsmall3225, hEvenS, ha128,
      ⟨hnot3a, hnot274a, hnot137bin⟩, ⟨h274n, hnot274sq⟩, ⟨h137S, hQS⟩,
      ⟨h137_dvd8, h137_32, h137_128, h137_256⟩, ⟨hQ_dvd8, hQ_32, hQ_128⟩, hQ_mod16, hQ_mod64,
      he16, ⟨h279n, hdisj⟩, h137_odd_excl⟩).trans (le_max_left _ _)
  · by_cases he64 : n.factorization 137089 % 64 = 32
    · have h85n : 85121 ∣ n := oddPrimeFromPower h lprime_137089 h137n lprime_85121 (by norm_num)
        (fromResidue (d := 32) he64 (dvd_pow_add_one_zmod (by reduce_mod_char)))
      have h85S : 85121 ∈ S := by
        have hsq85 : 85121 ^ 2 ∣ n := by
          by_contra hnot
          have h85s := simpleOfNotSquare hn0 lprime_85121 h85n hnot
          have h5s := simpleOfNotSquare hn0 (by norm_num) h5n h5_not_sq
          exact h3_not_sq (two_source_sq_dvd h (by norm_num) h5n lprime_85121 h85n (by norm_num)
            (by norm_num) (by norm_num) (by rw [h5s]; norm_num) (by rw [h85s]; norm_num))
        exact (hS 85121).mpr ⟨lprime_85121, by norm_num, hsq85⟩
      have h168n : 168449 ∣ n := oddPrimeFromPower h lprime_137089 h137n lprime_168449 (by norm_num)
        (fromResidue (d := 32) he64 (dvd_pow_add_one_zmod (by reduce_mod_char)))
      have h168S : 168449 ∈ S := by
        have hsq168 : 168449 ^ 2 ∣ n := by
          by_contra hnot
          have h168s := simpleOfNotSquare hn0 lprime_168449 h168n hnot
          have h5s := simpleOfNotSquare hn0 (by norm_num) h5n h5_not_sq
          exact h3_not_sq (two_source_sq_dvd h (by norm_num) h5n lprime_168449 h168n (by norm_num)
            (by norm_num) (by norm_num) (by rw [h5s]; norm_num) (by rw [h168s]; norm_num))
        exact (hS 168449).mpr ⟨lprime_168449, by norm_num, hsq168⟩
      have hcard5 : 5 ≤ S.card := by
        have hsub : ({85121, 168449, 137089, 67280421310721} : Finset ℕ) ⊆ S := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hle : ∏ z ∈ ({85121, 168449, 137089, 67280421310721} : Finset ℕ), (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
          rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
          norm_num
        have hc := card_gt_of_thick_subset hsub hthick hle
        rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
            Finset.card_pair (by norm_num)] at hc
        exact hc
      have hmin4693 : ∀ z ∈ S, 4693 ≤ z := min_z_4693 hcard5 h85S h137S h168S hsize hadm2
      have h137_64_excl : ¬ 9 ∣ n.factorization 137089 ∧ ¬ 19 ∣ n.factorization 137089 ∧
          ¬ 25 ∣ n.factorization 137089 :=
        ⟨odd_mult_excl_pow2 (k := 5) (m := 9) h lprime_137089 h137sq ⟨4, by norm_num⟩
           lprime_577 (by norm_num) (blocked 577 lprime_577 (by norm_num) (by norm_num))
           (by simpa using he64) (by reduce_mod_char),
         odd_mult_excl_pow2 (k := 5) (m := 19) h lprime_137089 h137sq ⟨9, by norm_num⟩
           lprime_1217 (by norm_num) (blocked 1217 lprime_1217 (by norm_num) (by norm_num))
           (by simpa using he64) (by reduce_mod_char),
         odd_mult_excl_pow2 (k := 5) (m := 25) h lprime_137089 h137sq ⟨12, by norm_num⟩
           lprime_1601 (by norm_num) (blocked 1601 lprime_1601 (by norm_num) (by norm_num))
           (by simpa using he64) (by reduce_mod_char)⟩
      exact (hA2 n ⟨h, hS, fun z hz => ⟨hmin4693 z hz, hsize z hz⟩, hadm2, hthick, ⟨hcard5, hcard44⟩,
        ⟨h3n, h5n, h7n, h19n, h31n, h223n, h607n⟩, hsmall3225, hEvenS, ha128,
        ⟨hnot3a, hnot274a, hnot137bin⟩, ⟨h274n, hnot274sq⟩, ⟨h137S, hQS⟩,
        ⟨h137_dvd8, h137_32, h137_128, h137_256⟩, ⟨hQ_dvd8, hQ_32, hQ_128⟩, hQ_mod16, hQ_mod64,
        he64, ⟨h85S, h168S⟩, h137_64_excl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases he512 : n.factorization 137089 % 512 = 256
      · have h23n : 23041 ∣ n := oddPrimeFromPower h lprime_137089 h137n lprime_23041 (by norm_num)
          (fromResidue (d := 256) he512 (dvd_pow_add_one_zmod (by reduce_mod_char)))
        have h23S : 23041 ∈ S := mem_S_of_blocked_succ h hS lprime_23041 (by norm_num) h23n
          (by norm_num : Nat.Prime 41) (by norm_num)
          (blocked 41 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        exact (hA3 n ⟨h, hS, fun z hz => ⟨hmin3225 z hz, hsize z hz⟩, hadm2, hthick, ⟨hcard3, hcard44⟩,
          ⟨h3n, h5n, h7n, h19n, h31n, h223n, h607n⟩, hsmall3225, hEvenS, ha128,
          ⟨hnot3a, hnot274a, hnot137bin⟩, ⟨h274n, hnot274sq⟩, ⟨h137S, hQS⟩,
          ⟨h137_dvd8, h137_32, h137_128, h137_256⟩, ⟨hQ_dvd8, hQ_32, hQ_128⟩, hQ_mod16, hQ_mod64,
          he512, h23S⟩).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have hd512 : 512 ∣ n.factorization 137089 :=
          dvd_512_of_classes h137_dvd8 he16 h137_32 he64 h137_128 h137_256 he512
        have hmod1024 : n.factorization 137089 % 1024 = 512 → 76801 ∈ S ∧ 4 ≤ S.card := by
          intro he1024
          have h76n : 76801 ∣ n := oddPrimeFromPower h lprime_137089 h137n lprime_76801 (by norm_num)
            (fromResidue (d := 512) he1024 (dvd_pow_add_one_zmod (by reduce_mod_char)))
          have h76S : 76801 ∈ S := mem_S_of_blocked_succ h hS lprime_76801 (by norm_num) h76n
            (by norm_num : Nat.Prime 11) (by norm_num)
            (blocked 11 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
          have hcard4 : 4 ≤ S.card := by
            have hsub : ({76801, 137089, 67280421310721} : Finset ℕ) ⊆ S := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have hle : ∏ z ∈ ({76801, 137089, 67280421310721} : Finset ℕ), (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
              rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]; norm_num
            have hc := card_gt_of_thick_subset hsub hthick hle
            rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)] at hc
            exact hc
          exact ⟨h76S, hcard4⟩
        have hcomp : ∀ t u, 9 ≤ t → Odd u → n.factorization 137089 = 2 ^ t * u →
            ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 137089 ∧ q ∣ 137089 ^ (2 ^ t) + 1 ∧
              2 ^ (t + 1) ∣ q - 1 ∧ ¬ 2 ^ (t + 7) ∣ q - 1 := by
          intro t u _ hu hEq
          obtain ⟨q, hqp, hq2', hq137, hqdvd, hqlo, hqhi⟩ := base137089_companion t
          have hqlift : q ∣ 137089 ^ n.factorization 137089 + 1 := by
            rw [hEq, pow_mul]
            exact hqdvd.trans (by simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (137089 ^ (2 ^ t)) 1)
          have hqn : q ∣ n := oddPrimeFromPower h lprime_137089 h137n hqp hq2' hqlift
          exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩, hq2', hq137, hqdvd, hqlo, hqhi⟩
        exact (hA4 n ⟨h, hS, fun z hz => ⟨hmin3225 z hz, hsize z hz⟩, hadm2, hthick, ⟨hcard3, hcard44⟩,
          ⟨h3n, h5n, h7n, h19n, h31n, h223n, h607n⟩, hsmall3225, hEvenS, ha128,
          ⟨hnot3a, hnot274a, hnot137bin⟩, ⟨h274n, hnot274sq⟩, ⟨h137S, hQS⟩,
          ⟨h137_dvd8, h137_32, h137_128, h137_256⟩, ⟨hQ_dvd8, hQ_32, hQ_128⟩, hQ_mod16, hQ_mod64,
          hd512, hmod1024, hcomp⟩).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R2

