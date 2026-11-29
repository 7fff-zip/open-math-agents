import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H3.R1
-- Splits step H3 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n is odd, a >= 269, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 401 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x63_sieve: a is no odd multiple of any of 173 new values d = 1 mod 2, 419 <= d <= 2543,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (139), a square dividing some p+1 (34).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 802 = 401.   H2 (OPEN): a mod 802 <> 401.
-- Both keep all parent conditions and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2 hiding H1 H2 H3 H4 main

-- H1: a is bounded when a mod 802 = 401.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 = 401 →
    (∀ k ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809} ∪
      {821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} ∪
      {1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733} ∪
      {1759, 1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341} ∪
      {2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    47 ∣ n →
    53 ∣ n →
    ¬ 71 ∣ n →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 802 <> 401.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 = 1 →
    269 ≤ padicValNat 2 n →
    ¬ 9 ∣ padicValNat 2 n →
    (3 ∣ padicValNat 2 n → 807 ≤ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 802 ≠ 401 →
    (∀ k ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809} ∪
      {821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} ∪
      {1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733} ∪
      {1759, 1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341} ∪
      {2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q ∈ ({3, 269, 347, 353, 383} : Finset ℕ) ∨ 401 ≤ q) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 13) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 67, 71, 101, 107, 127, 131} : Finset ℕ)) →
    ¬ (67 ∣ n ∧ 101 ∣ n) →
    47 ∣ n →
    53 ∣ n →
    ¬ 71 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x63_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 419) h  -- d = 419: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 419 = (2 ^ 200) ^ 2 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5867 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 421) h  -- d = 421: 13 | 4211+1, 389+1
    rw [show (2:ℕ) ^ 421 = (2 ^ 200) ^ 2 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 433) h  -- d = 433: 5 | 19979+1, 389+1
    rw [show (2:ℕ) ^ 433 = (2 ^ 200) ^ 2 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837017 (by norm_num))
    have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 439) h  -- d = 439: 7 | 3740281+1, 13+1
    rw [show (2:ℕ) ^ 439 = (2 ^ 200) ^ 2 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3740281 : 3740281 ∈ P := S2 3740281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3740281 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 443) h  -- d = 443: 31 | 48731+1, 2851+1
    rw [show (2:ℕ) ^ 443 = (2 ^ 200) ^ 2 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48731 : 48731 ∈ P := S2 48731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48731 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 48731 g48731 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 449) h  -- d = 449: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 449 = (2 ^ 200) ^ 2 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 461) h  -- d = 461: 7^2 | 110641+1
    rw [show (2:ℕ) ^ 461 = (2 ^ 200) ^ 2 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110641 : 110641 ∈ P := S2 110641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110641 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110641 g110641 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 467) h  -- d = 467: 11 | 16851229+1, 131+1
    rw [show (2:ℕ) ^ 467 = (2 ^ 200) ^ 2 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33702457 : 33702457 ∈ P := S2 33702457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33702457 (by norm_num))
    have g16851229 : 16851229 ∈ P := S1 16851229 (by norm_num) (by norm_num) (hnz (by norm_num)) 33702457 g33702457 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16851229 g16851229 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 479) h  -- d = 479: 71 | 3833+1, 2129+1
    rw [show (2:ℕ) ^ 479 = (2 ^ 200) ^ 2 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3833 : 3833 ∈ P := S2 3833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3833 (by norm_num))
    have g38321 : 38321 ∈ P := S2 38321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38321 (by norm_num))
    have g2129 : 2129 ∈ P := S1 2129 (by norm_num) (by norm_num) (hnz (by norm_num)) 38321 g38321 (by norm_num)
    exact absurd (S3 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 3833 g3833 2129 g2129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 499) h  -- d = 499: 7 | 163673+1, 433+1
    rw [show (2:ℕ) ^ 499 = (2 ^ 200) ^ 2 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g163673 : 163673 ∈ P := S2 163673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163673 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 163673 g163673 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 163673 g163673 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 509) h  -- d = 509: 5 | 1019+1, 389+1
    rw [show (2:ℕ) ^ 509 = (2 ^ 200) ^ 2 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1019 : 1019 ∈ P := S2 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1019 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 521) h  -- d = 521: 11 | 501203+1, 131+1
    rw [show (2:ℕ) ^ 521 = (2 ^ 200) ^ 2 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 501203 g501203 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 523) h  -- d = 523: 11 | 36667531+1, 131+1
    rw [show (2:ℕ) ^ 523 = (2 ^ 200) ^ 2 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36667531 : 36667531 ∈ P := S2 36667531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36667531 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 36667531 g36667531 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 541) h  -- d = 541: 23 | 2851+1, 229+1
    rw [show (2:ℕ) ^ 541 = (2 ^ 200) ^ 2 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g86561 : 86561 ∈ P := S2 86561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86561 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 86561 g86561 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 557) h  -- d = 557: 31 | 2851+1, 743+1
    rw [show (2:ℕ) ^ 557 = (2 ^ 200) ^ 2 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4457 : 4457 ∈ P := S2 4457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4457 (by norm_num))
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 569) h  -- d = 569: 11 | 197+1, 131+1
    rw [show (2:ℕ) ^ 569 = (2 ^ 200) ^ 2 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10243 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 577) h  -- d = 577: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 577 = (2 ^ 200) ^ 2 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g75011 : 75011 ∈ P := S2 75011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75011 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 75011 g75011 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 587) h  -- d = 587: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 587 = (2 ^ 200) ^ 2 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2769467 : 2769467 ∈ P := S2 2769467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2769467 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 593) h  -- d = 593: 11 | 1187+1, 131+1
    rw [show (2:ℕ) ^ 593 = (2 ^ 200) ^ 2 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1187 : 1187 ∈ P := S2 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1187 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1187 g1187 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 607) h  -- d = 607: 5 | 389+1, 229+1
    rw [show (2:ℕ) ^ 607 = (2 ^ 200) ^ 3 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g115331 : 115331 ∈ P := S2 115331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115331 (by norm_num))
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 115331 g115331 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1373 g1373 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 617) h  -- d = 617: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 617 = (2 ^ 200) ^ 3 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4937 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 631) h  -- d = 631: 5 | 8309009+1, 2689+1
    rw [show (2:ℕ) ^ 631 = (2 ^ 200) ^ 3 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8309009 (by norm_num))
    have g2689 : 2689 ∈ P := S1 2689 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 2689 g2689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 641) h  -- d = 641: 31 | 353833+1, 2851+1
    rw [show (2:ℕ) ^ 641 = (2 ^ 200) ^ 3 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g353833 : 353833 ∈ P := S2 353833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 353833 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 353833 g353833 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 647) h  -- d = 647: 5 | 4570409+1, 9021769+1
    rw [show (2:ℕ) ^ 647 = (2 ^ 200) ^ 3 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4570409 : 4570409 ∈ P := S2 4570409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4570409 (by norm_num))
    have g9021769 : 9021769 ∈ P := S2 9021769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9021769 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4570409 g4570409 9021769 g9021769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 653) h  -- d = 653: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 653 = (2 ^ 200) ^ 3 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem x63_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 659) h  -- d = 659: 5 | 67219+1, 284689+1
    rw [show (2:ℕ) ^ 659 = (2 ^ 200) ^ 3 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67219 : 67219 ∈ P := S2 67219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67219 (by norm_num))
    have g284689 : 284689 ∈ P := S2 284689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284689 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 67219 g67219 284689 g284689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 661) h  -- d = 661: 7 | 206233+1, 4611137+1
    rw [show (2:ℕ) ^ 661 = (2 ^ 200) ^ 3 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g206233 : 206233 ∈ P := S2 206233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206233 (by norm_num))
    have g4611137 : 4611137 ∈ P := S2 4611137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4611137 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 206233 g206233 4611137 g4611137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 677) h  -- d = 677: 5 | 2920579+1, 6190489+1
    rw [show (2:ℕ) ^ 677 = (2 ^ 200) ^ 3 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2920579 : 2920579 ∈ P := S2 2920579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2920579 (by norm_num))
    have g6190489 : 6190489 ∈ P := S2 6190489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6190489 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2920579 g2920579 6190489 g6190489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 683) h  -- d = 683: 5^2 | 14449+1
    rw [show (2:ℕ) ^ 683 = (2 ^ 200) ^ 3 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1676083 : 1676083 ∈ P := S2 1676083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1676083 (by norm_num))
    have g14449 : 14449 ∈ P := S1 14449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1676083 g1676083 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14449 g14449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 709) h  -- d = 709: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 709 = (2 ^ 200) ^ 3 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 719) h  -- d = 719: 5 | 389+1, 8629+1
    rw [show (2:ℕ) ^ 719 = (2 ^ 200) ^ 3 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g34513 : 34513 ∈ P := S2 34513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34513 (by norm_num))
    have g17257 : 17257 ∈ P := S1 17257 (by norm_num) (by norm_num) (hnz (by norm_num)) 34513 g34513 (by norm_num)
    have g8629 : 8629 ∈ P := S1 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) 17257 g17257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 8629 g8629 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 727) h  -- d = 727: 5 | 389+1, 139+1
    rw [show (2:ℕ) ^ 727 = (2 ^ 200) ^ 3 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g11633 : 11633 ∈ P := S2 11633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11633 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 11633 g11633 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 743) h  -- d = 743: 5 | 4343579+1, 59+1
    rw [show (2:ℕ) ^ 743 = (2 ^ 200) ^ 3 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4343579 : 4343579 ∈ P := S2 4343579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4343579 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 751) h  -- d = 751: 11 | 274867+1, 6247+1
    rw [show (2:ℕ) ^ 751 = (2 ^ 200) ^ 3 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274867 (by norm_num))
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 769) h  -- d = 769: 11 | 18457+1, 131+1
    rw [show (2:ℕ) ^ 769 = (2 ^ 200) ^ 3 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36913 : 36913 ∈ P := S2 36913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36913 (by norm_num))
    have g18457 : 18457 ∈ P := S1 18457 (by norm_num) (by norm_num) (hnz (by norm_num)) 36913 g36913 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 18457 g18457 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 773) h  -- d = 773: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 773 = (2 ^ 200) ^ 3 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g533371 : 533371 ∈ P := S2 533371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533371 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 533371 g533371 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 787) h  -- d = 787: 5 | 78569+1, 389+1
    rw [show (2:ℕ) ^ 787 = (2 ^ 200) ^ 3 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g942827 : 942827 ∈ P := S2 942827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 942827 (by norm_num))
    have g78569 : 78569 ∈ P := S1 78569 (by norm_num) (by norm_num) (hnz (by norm_num)) 942827 g942827 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 78569 g78569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 797) h  -- d = 797: 11 | 16829+1, 131+1
    rw [show (2:ℕ) ^ 797 = (2 ^ 200) ^ 3 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g875107 : 875107 ∈ P := S2 875107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 875107 (by norm_num))
    have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 875107 g875107 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16829 g16829 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 807) h  -- d = 807: 5^2 | 11299+1
    rw [show (2:ℕ) ^ 807 = (2 ^ 200) ^ 4 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11299 : 11299 ∈ P := S2 11299 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11299 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11299 g11299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 809) h  -- d = 809: 11 | 14563+1, 601897+1
    rw [show (2:ℕ) ^ 809 = (2 ^ 200) ^ 4 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14563 : 14563 ∈ P := S2 14563 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14563 (by norm_num))
    have g601897 : 601897 ∈ P := S2 601897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 601897 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14563 g14563 601897 g601897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 821) h  -- d = 821: 5 | 6569+1, 389+1
    rw [show (2:ℕ) ^ 821 = (2 ^ 200) ^ 4 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6569 : 6569 ∈ P := S2 6569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6569 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569 g6569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 823) h  -- d = 823: 7 | 158017+1, 13+1
    rw [show (2:ℕ) ^ 823 = (2 ^ 200) ^ 4 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g316033 : 316033 ∈ P := S2 316033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316033 (by norm_num))
    have g158017 : 158017 ∈ P := S1 158017 (by norm_num) (by norm_num) (hnz (by norm_num)) 316033 g316033 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 158017 g158017 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 853) h  -- d = 853: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 853 = (2 ^ 200) ^ 4 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2465171 (by norm_num))
    have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 859) h  -- d = 859: 5^2 | 499+1
    rw [show (2:ℕ) ^ 859 = (2 ^ 200) ^ 4 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4045891 : 4045891 ∈ P := S2 4045891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4045891 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4045891 g4045891 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 877) h  -- d = 877: 5 | 29819+1, 389+1
    rw [show (2:ℕ) ^ 877 = (2 ^ 200) ^ 4 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29819 : 29819 ∈ P := S2 29819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29819 g29819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 881) h  -- d = 881: 5^2 | 42295049+1
    rw [show (2:ℕ) ^ 881 = (2 ^ 200) ^ 4 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42295049 : 42295049 ∈ P := S2 42295049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42295049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42295049 g42295049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 883) h  -- d = 883: 7 | 294923+1, 10597+1
    rw [show (2:ℕ) ^ 883 = (2 ^ 200) ^ 4 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294923 : 294923 ∈ P := S2 294923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294923 (by norm_num))
    have g21193 : 21193 ∈ P := S2 21193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21193 (by norm_num))
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21193 g21193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 294923 g294923 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 887) h  -- d = 887: 11^2 | 5323+1
    rw [show (2:ℕ) ^ 887 = (2 ^ 200) ^ 4 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5323 : 5323 ∈ P := S2 5323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5323 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5323 g5323 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 911) h  -- d = 911: 5 | 389+1, 409+1
    rw [show (2:ℕ) ^ 911 = (2 ^ 200) ^ 4 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 830833 (by norm_num))
    have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 409 g409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 919) h  -- d = 919: 5^2 | 118799+1
    rw [show (2:ℕ) ^ 919 = (2 ^ 200) ^ 4 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14968673 : 14968673 ∈ P := S2 14968673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14968673 (by norm_num))
    have g118799 : 118799 ∈ P := S1 118799 (by norm_num) (by norm_num) (hnz (by norm_num)) 14968673 g14968673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 118799 g118799 (by norm_num)

theorem x63_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 929) h  -- d = 929: 5 | 19+1, 1619+1
    rw [show (2:ℕ) ^ 929 = (2 ^ 200) ^ 4 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8243947 : 8243947 ∈ P := S2 8243947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8243947 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 (by norm_num)
    have g1619 : 1619 ∈ P := S1 1619 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1619 g1619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 937) h  -- d = 937: 5 | 20795779+1, 40172939+1
    rw [show (2:ℕ) ^ 937 = (2 ^ 200) ^ 4 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20795779 : 20795779 ∈ P := S2 20795779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20795779 (by norm_num))
    have g40172939 : 40172939 ∈ P := S2 40172939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40172939 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20795779 g20795779 40172939 g40172939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 941) h  -- d = 941: 5 | 1738969+1, 389+1
    rw [show (2:ℕ) ^ 941 = (2 ^ 200) ^ 4 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1738969 : 1738969 ∈ P := S2 1738969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1738969 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1738969 g1738969 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 947) h  -- d = 947: 5 | 13259+1, 389+1
    rw [show (2:ℕ) ^ 947 = (2 ^ 200) ^ 4 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13259 : 13259 ∈ P := S2 13259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13259 g13259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 967) h  -- d = 967: 23 | 2851+1, 4691+1
    rw [show (2:ℕ) ^ 967 = (2 ^ 200) ^ 4 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g440953 : 440953 ∈ P := S2 440953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440953 (by norm_num))
    have g4691 : 4691 ∈ P := S1 4691 (by norm_num) (by norm_num) (hnz (by norm_num)) 440953 g440953 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 4691 g4691 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 971) h  -- d = 971: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 971 = (2 ^ 200) ^ 4 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g495211 : 495211 ∈ P := S2 495211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 495211 (by norm_num))
    have g123803 : 123803 ∈ P := S1 123803 (by norm_num) (by norm_num) (hnz (by norm_num)) 495211 g495211 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 123803 g123803 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 977) h  -- d = 977: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 977 = (2 ^ 200) ^ 4 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g7128193 : 7128193 ∈ P := S2 7128193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7128193 (by norm_num))
    have g3564097 : 3564097 ∈ P := S1 3564097 (by norm_num) (by norm_num) (hnz (by norm_num)) 7128193 g7128193 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 3564097 g3564097 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 991) h  -- d = 991: 5 | 3060209+1, 1229+1
    rw [show (2:ℕ) ^ 991 = (2 ^ 200) ^ 4 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3060209 : 3060209 ∈ P := S2 3060209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3060209 (by norm_num))
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 1229 g1229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 997) h  -- d = 997: 23 | 27557081+1, 2851+1
    rw [show (2:ℕ) ^ 997 = (2 ^ 200) ^ 4 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27557081 : 27557081 ∈ P := S2 27557081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27557081 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27557081 g27557081 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1009) h  -- d = 1009: 131 | 962587+1, 101917+1
    rw [show (2:ℕ) ^ 1009 = (2 ^ 200) ^ 5 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g962587 : 962587 ∈ P := S2 962587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 962587 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1013) h  -- d = 1013: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 1013 = (2 ^ 200) ^ 5 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2027 : 2027 ∈ P := S2 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2027 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1021) h  -- d = 1021: 23 | 10211+1, 2851+1
    rw [show (2:ℕ) ^ 1021 = (2 ^ 200) ^ 5 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10211 : 10211 ∈ P := S2 10211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10211 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 10211 g10211 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1039) h  -- d = 1039: 5 | 829+1, 389+1
    rw [show (2:ℕ) ^ 1039 = (2 ^ 200) ^ 5 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155851 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1041) h  -- d = 1041: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 1041 = (2 ^ 200) ^ 5 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2083 : 2083 ∈ P := S2 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2083 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1049) h  -- d = 1049: 5^2 | 2099+1
    rw [show (2:ℕ) ^ 1049 = (2 ^ 200) ^ 5 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2099 : 2099 ∈ P := S2 2099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099 g2099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1093) h  -- d = 1093: 11 | 306041+1, 131+1
    rw [show (2:ℕ) ^ 1093 = (2 ^ 200) ^ 5 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g306041 : 306041 ∈ P := S2 306041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 306041 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1097) h  -- d = 1097: 13^2 | 1237417+1
    rw [show (2:ℕ) ^ 1097 = (2 ^ 200) ^ 5 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 97 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1237417 : 1237417 ∈ P := S2 1237417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1237417 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237417 g1237417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1103) h  -- d = 1103: 5 | 227219+1, 389+1
    rw [show (2:ℕ) ^ 1103 = (2 ^ 200) ^ 5 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1151) h  -- d = 1151: 7 | 307+1, 13+1
    rw [show (2:ℕ) ^ 1151 = (2 ^ 200) ^ 5 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9209 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
    have g264731 : 264731 ∈ P := S2 264731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264731 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 264731 g264731 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1171) h  -- d = 1171: 19 | 25763+1, 113+1
    rw [show (2:ℕ) ^ 1171 = (2 ^ 200) ^ 5 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25763 : 25763 ∈ P := S2 25763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25763 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1181) h  -- d = 1181: 19 | 59051+1, 37+1
    rw [show (2:ℕ) ^ 1181 = (2 ^ 200) ^ 5 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g59051 : 59051 ∈ P := S2 59051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59051 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1193) h  -- d = 1193: 7^2 | 4507+1
    rw [show (2:ℕ) ^ 1193 = (2 ^ 200) ^ 5 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g324497 : 324497 ∈ P := S2 324497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324497 (by norm_num))
    have g54083 : 54083 ∈ P := S1 54083 (by norm_num) (by norm_num) (hnz (by norm_num)) 324497 g324497 (by norm_num)
    have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 54083 g54083 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1201) h  -- d = 1201: 11 | 131+1, 80167+1
    rw [show (2:ℕ) ^ 1201 = (2 ^ 200) ^ 6 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1924003 : 1924003 ∈ P := S2 1924003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1924003 (by norm_num))
    have g481001 : 481001 ∈ P := S1 481001 (by norm_num) (by norm_num) (hnz (by norm_num)) 1924003 g1924003 (by norm_num)
    have g80167 : 80167 ∈ P := S1 80167 (by norm_num) (by norm_num) (hnz (by norm_num)) 481001 g481001 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 80167 g80167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1223) h  -- d = 1223: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 1223 = (2 ^ 200) ^ 6 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 594379 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem x63_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1227) h  -- d = 1227: 5^2 | 2422099+1
    rw [show (2:ℕ) ^ 1227 = (2 ^ 200) ^ 6 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2422099 : 2422099 ∈ P := S2 2422099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2422099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2422099 g2422099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1229) h  -- d = 1229: 5 | 2459+1, 389+1
    rw [show (2:ℕ) ^ 1229 = (2 ^ 200) ^ 6 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2459 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1237) h  -- d = 1237: 5^2 | 3299+1
    rw [show (2:ℕ) ^ 1237 = (2 ^ 200) ^ 6 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19793 (by norm_num))
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1249) h  -- d = 1249: 5 | 3539+1, 389+1
    rw [show (2:ℕ) ^ 1249 = (2 ^ 200) ^ 6 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42467 (by norm_num))
    have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1277) h  -- d = 1277: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 1277 = (2 ^ 200) ^ 6 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3432577 : 3432577 ∈ P := S2 3432577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3432577 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432577 g3432577 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1279) h  -- d = 1279: 7^2 | 3107971+1
    rw [show (2:ℕ) ^ 1279 = (2 ^ 200) ^ 6 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3107971 : 3107971 ∈ P := S2 3107971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3107971 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3107971 g3107971 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1283) h  -- d = 1283: 5^2 | 7699+1
    rw [show (2:ℕ) ^ 1283 = (2 ^ 200) ^ 6 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7699 : 7699 ∈ P := S2 7699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7699 g7699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1289) h  -- d = 1289: 31 | 30937+1, 2851+1
    rw [show (2:ℕ) ^ 1289 = (2 ^ 200) ^ 6 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30937 : 30937 ∈ P := S2 30937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30937 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 30937 g30937 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1291) h  -- d = 1291: 11 | 263+1, 131+1
    rw [show (2:ℕ) ^ 1291 = (2 ^ 200) ^ 6 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28403 : 28403 ∈ P := S2 28403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28403 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 28403 g28403 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263 g263 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1293) h  -- d = 1293: 5 | 29+1, 379+1
    rw [show (2:ℕ) ^ 1293 = (2 ^ 200) ^ 6 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43963 : 43963 ∈ P := S2 43963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43963 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 43963 g43963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1307) h  -- d = 1307: 7 | 10457+1, 83+1
    rw [show (2:ℕ) ^ 1307 = (2 ^ 200) ^ 6 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10457 : 10457 ∈ P := S2 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10457 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1319) h  -- d = 1319: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 1319 = (2 ^ 200) ^ 6 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11142913 : 11142913 ∈ P := S2 11142913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11142913 (by norm_num))
    have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 5571457 g5571457 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1327) h  -- d = 1327: 11 | 7963+1, 131+1
    rw [show (2:ℕ) ^ 1327 = (2 ^ 200) ^ 6 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7963 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1361) h  -- d = 1361: 11^2 | 10889+1
    rw [show (2:ℕ) ^ 1361 = (2 ^ 200) ^ 6 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10889 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1367) h  -- d = 1367: 5 | 688969+1, 389+1
    rw [show (2:ℕ) ^ 1367 = (2 ^ 200) ^ 6 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g688969 : 688969 ∈ P := S2 688969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 688969 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1399) h  -- d = 1399: 13 | 103+1, 389+1
    rw [show (2:ℕ) ^ 1399 = (2 ^ 200) ^ 6 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33577 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1409) h  -- d = 1409: 5 | 2819+1, 389+1
    rw [show (2:ℕ) ^ 1409 = (2 ^ 200) ^ 7 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2819 : 2819 ∈ P := S2 2819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2819 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2819 g2819 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1427) h  -- d = 1427: 13 | 693523+1, 5628089+1
    rw [show (2:ℕ) ^ 1427 = (2 ^ 200) ^ 7 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g693523 : 693523 ∈ P := S2 693523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 693523 (by norm_num))
    have g5628089 : 5628089 ∈ P := S2 5628089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5628089 (by norm_num))
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 693523 g693523 5628089 g5628089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1439) h  -- d = 1439: 13^2 | 5640881+1
    rw [show (2:ℕ) ^ 1439 = (2 ^ 200) ^ 7 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5640881 : 5640881 ∈ P := S2 5640881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5640881 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5640881 g5640881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1451) h  -- d = 1451: 5 | 89+1, 389+1
    rw [show (2:ℕ) ^ 1451 = (2 ^ 200) ^ 7 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14626081 : 14626081 ∈ P := S2 14626081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14626081 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 14626081 g14626081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1461) h  -- d = 1461: 17 | 101+1, 373+1
    rw [show (2:ℕ) ^ 1461 = (2 ^ 200) ^ 7 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1054843 : 1054843 ∈ P := S2 1054843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1054843 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1054843 g1054843 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 1054843 g1054843 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1481) h  -- d = 1481: 5 | 145139+1, 19+1
    rw [show (2:ℕ) ^ 1481 = (2 ^ 200) ^ 7 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g145139 : 145139 ∈ P := S2 145139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 145139 (by norm_num))
    have g2963 : 2963 ∈ P := S2 2963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2963 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2963 g2963 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 145139 g145139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1483) h  -- d = 1483: 13 | 296243+1, 389+1
    rw [show (2:ℕ) ^ 1483 = (2 ^ 200) ^ 7 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31994243 : 31994243 ∈ P := S2 31994243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31994243 (by norm_num))
    have g296243 : 296243 ∈ P := S1 296243 (by norm_num) (by norm_num) (hnz (by norm_num)) 31994243 g31994243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 296243 g296243 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1487) h  -- d = 1487: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 1487 = (2 ^ 200) ^ 7 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g321193 : 321193 ∈ P := S2 321193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321193 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 321193 g321193 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1493) h  -- d = 1493: 5^2 | 391249+1
    rw [show (2:ℕ) ^ 1493 = (2 ^ 200) ^ 7 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14084963 (by norm_num))
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)

theorem x63_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1789, 1797, 1803, 1823} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1499) h  -- d = 1499: 7 | 937+1, 13+1
    rw [show (2:ℕ) ^ 1499 = (2 ^ 200) ^ 7 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g44971 : 44971 ∈ P := S2 44971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44971 (by norm_num))
    have g11243 : 11243 ∈ P := S1 11243 (by norm_num) (by norm_num) (hnz (by norm_num)) 44971 g44971 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 11243 g11243 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 937 g937 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1509) h  -- d = 1509: 7^2 | 20127043+1
    rw [show (2:ℕ) ^ 1509 = (2 ^ 200) ^ 7 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20127043 : 20127043 ∈ P := S2 20127043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20127043 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20127043 g20127043 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1511) h  -- d = 1511: 7 | 2267+1, 13+1
    rw [show (2:ℕ) ^ 1511 = (2 ^ 200) ^ 7 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9067 : 9067 ∈ P := S2 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9067 (by norm_num))
    have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1523) h  -- d = 1523: 7 | 1777+1, 13+1
    rw [show (2:ℕ) ^ 1523 = (2 ^ 200) ^ 7 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21323 : 21323 ∈ P := S2 21323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21323 (by norm_num))
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 21323 g21323 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1531) h  -- d = 1531: 31 | 24260227+1, 2851+1
    rw [show (2:ℕ) ^ 1531 = (2 ^ 200) ^ 7 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24260227 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1559) h  -- d = 1559: 11 | 12473+1, 131+1
    rw [show (2:ℕ) ^ 1559 = (2 ^ 200) ^ 7 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S2 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1567) h  -- d = 1567: 7^2 | 2351+1
    rw [show (2:ℕ) ^ 1567 = (2 ^ 200) ^ 7 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9403 : 9403 ∈ P := S2 9403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9403 (by norm_num))
    have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 9403 g9403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1571) h  -- d = 1571: 5 | 12569+1, 419+1
    rw [show (2:ℕ) ^ 1571 = (2 ^ 200) ^ 7 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12569 : 12569 ∈ P := S2 12569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12569 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1579) h  -- d = 1579: 5 | 34739+1, 389+1
    rw [show (2:ℕ) ^ 1579 = (2 ^ 200) ^ 7 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34739 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1601) h  -- d = 1601: 5 | 89+1, 389+1
    rw [show (2:ℕ) ^ 1601 = (2 ^ 200) ^ 8 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3203 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1609) h  -- d = 1609: 5^2 | 149+1
    rw [show (2:ℕ) ^ 1609 = (2 ^ 200) ^ 8 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16091 : 16091 ∈ P := S2 16091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16091 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 16091 g16091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1613) h  -- d = 1613: 5^2 | 3138899+1
    rw [show (2:ℕ) ^ 1613 = (2 ^ 200) ^ 8 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3138899 : 3138899 ∈ P := S2 3138899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3138899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3138899 g3138899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1621) h  -- d = 1621: 5 | 29179+1, 2995609+1
    rw [show (2:ℕ) ^ 1621 = (2 ^ 200) ^ 8 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29179 : 29179 ∈ P := S2 29179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29179 (by norm_num))
    have g2995609 : 2995609 ∈ P := S2 2995609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2995609 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29179 g29179 2995609 g2995609 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1627) h  -- d = 1627: 5 | 5375609+1, 59729+1
    rw [show (2:ℕ) ^ 1627 = (2 ^ 200) ^ 8 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5375609 : 5375609 ∈ P := S2 5375609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5375609 (by norm_num))
    have g59729 : 59729 ∈ P := S1 59729 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5375609 g5375609 59729 g59729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 23 | 6064547+1, 2851+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1669) h  -- d = 1669: 13 | 16691+1, 389+1
    rw [show (2:ℕ) ^ 1669 = (2 ^ 200) ^ 8 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16691 : 16691 ∈ P := S2 16691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16691 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 16691 g16691 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1699) h  -- d = 1699: 11 | 118931+1, 131+1
    rw [show (2:ℕ) ^ 1699 = (2 ^ 200) ^ 8 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g118931 : 118931 ∈ P := S2 118931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118931 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 118931 g118931 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1713) h  -- d = 1713: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 1713 = (2 ^ 200) ^ 8 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274081 : 274081 ∈ P := S2 274081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274081 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 274081 g274081 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1721) h  -- d = 1721: 13 | 389+1, 1117+1
    rw [show (2:ℕ) ^ 1721 = (2 ^ 200) ^ 8 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533313 (by norm_num))
    have g60317 : 60317 ∈ P := S1 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 (by norm_num)
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1117 g1117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1733) h  -- d = 1733: 17^2 | 3467+1
    rw [show (2:ℕ) ^ 1733 = (2 ^ 200) ^ 8 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3467 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1759) h  -- d = 1759: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 1759 = (2 ^ 200) ^ 8 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g15099257 : 15099257 ∈ P := S2 15099257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15099257 (by norm_num))
    have g2516543 : 2516543 ∈ P := S1 2516543 (by norm_num) (by norm_num) (hnz (by norm_num)) 15099257 g15099257 (by norm_num)
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 2516543 g2516543 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1789) h  -- d = 1789: 7 | 42937+1, 318443+1
    rw [show (2:ℕ) ^ 1789 = (2 ^ 200) ^ 8 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42937 (by norm_num))
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318443 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1797) h  -- d = 1797: 7 | 4493+1, 13+1
    rw [show (2:ℕ) ^ 1797 = (2 ^ 200) ^ 8 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17971 : 17971 ∈ P := S2 17971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17971 (by norm_num))
    have g4493 : 4493 ∈ P := S1 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) 17971 g17971 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4493 g4493 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1803) h  -- d = 1803: 11^2 | 5807+1
    rw [show (2:ℕ) ^ 1803 = (2 ^ 200) ^ 9 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16573177 : 16573177 ∈ P := S2 16573177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16573177 (by norm_num))
    have g5807 : 5807 ∈ P := S1 5807 (by norm_num) (by norm_num) (hnz (by norm_num)) 16573177 g16573177 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5807 g5807 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 131 | 43753+1, 101917+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S2 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)

theorem x63_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1839) h  -- d = 1839: 7 | 14713+1, 13+1
    rw [show (2:ℕ) ^ 1839 = (2 ^ 200) ^ 9 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14713 : 14713 ∈ P := S2 14713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14713 (by norm_num))
    have g55171 : 55171 ∈ P := S2 55171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55171 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 55171 g55171 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14713 g14713 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1857) h  -- d = 1857: 5^2 | 14449+1
    rw [show (2:ℕ) ^ 1857 = (2 ^ 200) ^ 9 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2109553 : 2109553 ∈ P := S2 2109553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2109553 (by norm_num))
    have g14449 : 14449 ∈ P := S1 14449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2109553 g2109553 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14449 g14449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1871) h  -- d = 1871: 11 | 1313443+1, 131+1
    rw [show (2:ℕ) ^ 1871 = (2 ^ 200) ^ 9 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1313443 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1889) h  -- d = 1889: 5 | 3779+1, 389+1
    rw [show (2:ℕ) ^ 1889 = (2 ^ 200) ^ 9 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3779 : 3779 ∈ P := S2 3779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3779 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3779 g3779 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1933) h  -- d = 1933: 13 | 139177+1, 389+1
    rw [show (2:ℕ) ^ 1933 = (2 ^ 200) ^ 9 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g278353 : 278353 ∈ P := S2 278353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278353 (by norm_num))
    have g139177 : 139177 ∈ P := S1 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) 278353 g278353 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1949) h  -- d = 1949: 5 | 1251259+1, 389+1
    rw [show (2:ℕ) ^ 1949 = (2 ^ 200) ^ 9 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1251259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1973) h  -- d = 1973: 5^2 | 1235099+1
    rw [show (2:ℕ) ^ 1973 = (2 ^ 200) ^ 9 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1235099 : 1235099 ∈ P := S2 1235099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1235099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1235099 g1235099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1979) h  -- d = 1979: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 1979 = (2 ^ 200) ^ 9 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g8802593 : 8802593 ∈ P := S2 8802593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8802593 (by norm_num))
    have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 8802593 g8802593 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 811 g811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1987) h  -- d = 1987: 11 | 11923+1, 131+1
    rw [show (2:ℕ) ^ 1987 = (2 ^ 200) ^ 9 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11923 : 11923 ∈ P := S2 11923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11923 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11923 g11923 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2017) h  -- d = 2017: 31 | 2936753+1, 2851+1
    rw [show (2:ℕ) ^ 2017 = (2 ^ 200) ^ 10 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2936753 : 2936753 ∈ P := S2 2936753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2936753 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2936753 g2936753 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2027) h  -- d = 2027: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 2027 = (2 ^ 200) ^ 10 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12163 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2029) h  -- d = 2029: 131 | 101917+1, 22531+1
    rw [show (2:ℕ) ^ 2029 = (2 ^ 200) ^ 10 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3019153 (by norm_num))
    have g22531 : 22531 ∈ P := S1 22531 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019153 g3019153 (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 22531 g22531 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2069) h  -- d = 2069: 23 | 4139+1, 2851+1
    rw [show (2:ℕ) ^ 2069 = (2 ^ 200) ^ 10 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4139 : 4139 ∈ P := S2 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4139 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2081) h  -- d = 2081: 5^2 | 16649+1
    rw [show (2:ℕ) ^ 2081 = (2 ^ 200) ^ 10 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16649 : 16649 ∈ P := S2 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2099) h  -- d = 2099: 23^2 | 9521+1
    rw [show (2:ℕ) ^ 2099 = (2 ^ 200) ^ 10 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34675481 : 34675481 ∈ P := S2 34675481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34675481 (by norm_num))
    have g9521 : 9521 ∈ P := S1 9521 (by norm_num) (by norm_num) (hnz (by norm_num)) 34675481 g34675481 (by norm_num)
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9521 g9521 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2103) h  -- d = 2103: 7 | 214507+1, 41+1
    rw [show (2:ℕ) ^ 2103 = (2 ^ 200) ^ 10 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214507 : 214507 ∈ P := S2 214507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214507 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 214507 g214507 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2129) h  -- d = 2129: 5 | 4259+1, 389+1
    rw [show (2:ℕ) ^ 2129 = (2 ^ 200) ^ 10 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4259 : 4259 ∈ P := S2 4259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4259 g4259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2141) h  -- d = 2141: 7 | 4283+1, 13+1
    rw [show (2:ℕ) ^ 2141 = (2 ^ 200) ^ 10 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4283 : 4283 ∈ P := S2 4283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4283 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4283 g4283 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2153) h  -- d = 2153: 5^2 | 4340449+1
    rw [show (2:ℕ) ^ 2153 = (2 ^ 200) ^ 10 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4340449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2199) h  -- d = 2199: 5 | 1037929+1, 389+1
    rw [show (2:ℕ) ^ 2199 = (2 ^ 200) ^ 10 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1037929 : 1037929 ∈ P := S2 1037929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1037929 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1037929 g1037929 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2203) h  -- d = 2203: 5 | 13219+1, 389+1
    rw [show (2:ℕ) ^ 2203 = (2 ^ 200) ^ 11 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13219 : 13219 ∈ P := S2 13219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13219 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13219 g13219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2217) h  -- d = 2217: 23 | 124153+1, 2851+1
    rw [show (2:ℕ) ^ 2217 = (2 ^ 200) ^ 11 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124153 : 124153 ∈ P := S2 124153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124153 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 124153 g124153 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2221) h  -- d = 2221: 5^2 | 1999+1
    rw [show (2:ℕ) ^ 2221 = (2 ^ 200) ^ 11 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39979 (by norm_num))
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2237) h  -- d = 2237: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 2237 = (2 ^ 200) ^ 11 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4670857 : 4670857 ∈ P := S2 4670857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4670857 (by norm_num))
    have g4643 : 4643 ∈ P := S1 4643 (by norm_num) (by norm_num) (hnz (by norm_num)) 4670857 g4670857 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4643 g4643 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2239) h  -- d = 2239: 5 | 29+1, 109+1
    rw [show (2:ℕ) ^ 2239 = (2 ^ 200) ^ 11 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107473 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 109 g109 (by norm_num) (by norm_num)) (by norm_num)

theorem x63_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2243) h  -- d = 2243: 5^2 | 3445249+1
    rw [show (2:ℕ) ^ 2243 = (2 ^ 200) ^ 11 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6890497 (by norm_num))
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2251) h  -- d = 2251: 23 | 36017+1, 2851+1
    rw [show (2:ℕ) ^ 2251 = (2 ^ 200) ^ 11 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36017 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2269) h  -- d = 2269: 23 | 10659763+1, 2851+1
    rw [show (2:ℕ) ^ 2269 = (2 ^ 200) ^ 11 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10659763 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2271) h  -- d = 2271: 23 | 18169+1, 2851+1
    rw [show (2:ℕ) ^ 2271 = (2 ^ 200) ^ 11 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S2 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2273) h  -- d = 2273: 5 | 379+1, 389+1
    rw [show (2:ℕ) ^ 2273 = (2 ^ 200) ^ 11 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4547 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2281) h  -- d = 2281: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 2281 = (2 ^ 200) ^ 11 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g95803 : 95803 ∈ P := S2 95803 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95803 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 95803 g95803 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2293) h  -- d = 2293: 5 | 12625259+1, 389+1
    rw [show (2:ℕ) ^ 2293 = (2 ^ 200) ^ 11 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12625259 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2333) h  -- d = 2333: 7^2 | 1287817+1
    rw [show (2:ℕ) ^ 2333 = (2 ^ 200) ^ 11 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1287817 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2339) h  -- d = 2339: 5 | 3119+1, 389+1
    rw [show (2:ℕ) ^ 2339 = (2 ^ 200) ^ 11 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S2 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g3119 : 3119 ∈ P := S1 3119 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3119 g3119 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2341) h  -- d = 2341: 131 | 101917+1, 523+1
    rw [show (2:ℕ) ^ 2341 = (2 ^ 200) ^ 11 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g98323 : 98323 ∈ P := S2 98323 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98323 (by norm_num))
    have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 98323 g98323 (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 523 g523 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2347) h  -- d = 2347: 7 | 14083+1, 503+1
    rw [show (2:ℕ) ^ 2347 = (2 ^ 200) ^ 11 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14083 : 14083 ∈ P := S2 14083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14083 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14083 g14083 503 g503 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2357) h  -- d = 2357: 5^2 | 23249449+1
    rw [show (2:ℕ) ^ 2357 = (2 ^ 200) ^ 11 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23249449 : 23249449 ∈ P := S2 23249449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23249449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23249449 g23249449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2377) h  -- d = 2377: 5 | 11489+1, 389+1
    rw [show (2:ℕ) ^ 2377 = (2 ^ 200) ^ 11 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137867 : 137867 ∈ P := S2 137867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137867 (by norm_num))
    have g11489 : 11489 ∈ P := S1 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) 137867 g137867 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2381) h  -- d = 2381: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 2381 = (2 ^ 200) ^ 11 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g228577 : 228577 ∈ P := S2 228577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 228577 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 228577 g228577 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2383) h  -- d = 2383: 5 | 389+1, 79+1
    rw [show (2:ℕ) ^ 2383 = (2 ^ 200) ^ 11 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57193 (by norm_num))
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2393) h  -- d = 2393: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 2393 = (2 ^ 200) ^ 11 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4787 : 4787 ∈ P := S2 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2399) h  -- d = 2399: 5 | 3531329+1, 29+1
    rw [show (2:ℕ) ^ 2399 = (2 ^ 200) ^ 11 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3531329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2441) h  -- d = 2441: 5 | 1191209+1, 59+1
    rw [show (2:ℕ) ^ 2441 = (2 ^ 200) ^ 12 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1191209 : 1191209 ∈ P := S2 1191209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1191209 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1191209 g1191209 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2447) h  -- d = 2447: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 2447 = (2 ^ 200) ^ 12 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19577 : 19577 ∈ P := S2 19577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19577 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19577 g19577 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 19577 g19577 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2477) h  -- d = 2477: 5 | 1789+1, 269+1
    rw [show (2:ℕ) ^ 2477 = (2 ^ 200) ^ 12 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64403 : 64403 ∈ P := S2 64403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64403 (by norm_num))
    have g1789 : 1789 ∈ P := S1 1789 (by norm_num) (by norm_num) (hnz (by norm_num)) 64403 g64403 (by norm_num)
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118897 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789 g1789 269 g269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2503) h  -- d = 2503: 23 | 2851+1, 1884481+1
    rw [show (2:ℕ) ^ 2503 = (2 ^ 200) ^ 12 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33920657 (by norm_num))
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 1884481 g1884481 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2517) h  -- d = 2517: 5 | 3181489+1, 389+1
    rw [show (2:ℕ) ^ 2517 = (2 ^ 200) ^ 12 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3181489 : 3181489 ∈ P := S2 3181489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3181489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2543) h  -- d = 2543: 5 | 1464769+1, 389+1
    rw [show (2:ℕ) ^ 2543 = (2 ^ 200) ^ 12 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464769 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem x63_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653} : Finset ℕ) ∪
      ({659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919} : Finset ℕ) ∪
      ({929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223} : Finset ℕ) ∪
      ({1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493} : Finset ℕ) ∪
      ({1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1789, 1797, 1803, 1823} : Finset ℕ) ∪
      ({1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239} : Finset ℕ) ∪
      ({2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) | h
  · exact x63_c0 hP h3P E d h
  · exact x63_c1 hP h3P E d h
  · exact x63_c2 hP h3P E d h
  · exact x63_c3 hP h3P E d h
  · exact x63_c4 hP h3P E d h
  · exact x63_c5 hP h3P E d h
  · exact x63_c6 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 b5 hf b7 b8 b9 b10 b11 b12 b13 b14 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have t1 := x63_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809} ∪
      {821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} ∪
      {1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733} ∪
      {1759, 1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341} ∪
      {2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ),
      1 * k ∈ (({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653} : Finset ℕ) ∪
      ({659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809, 821, 823, 853, 859, 877, 881, 883, 887, 911, 919} : Finset ℕ) ∪
      ({929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223} : Finset ℕ) ∪
      ({1227, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493} : Finset ℕ) ∪
      ({1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733, 1759, 1789, 1797, 1803, 1823} : Finset ℕ) ∪
      ({1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239} : Finset ℕ) ∪
      ({2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341, 2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 521, 523, 541, 557, 569, 577, 587, 593, 607, 617, 631, 641, 647, 653, 659, 661, 677, 683, 709, 719, 727, 743, 751, 769, 773, 787, 797, 807, 809} ∪
      {821, 823, 853, 859, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 991, 997, 1009, 1013, 1021, 1039, 1041, 1049, 1093, 1097, 1103, 1151, 1153, 1171, 1181, 1193, 1201, 1223, 1227, 1229, 1237, 1249, 1277} ∪
      {1279, 1283, 1289, 1291, 1293, 1307, 1319, 1327, 1361, 1367, 1399, 1409, 1427, 1439, 1451, 1461, 1481, 1483, 1487, 1493, 1499, 1509, 1511, 1523, 1531, 1559, 1567, 1571, 1579, 1601, 1609, 1613, 1621, 1627, 1667, 1669, 1699, 1713, 1721, 1733} ∪
      {1759, 1789, 1797, 1803, 1823, 1839, 1857, 1871, 1889, 1933, 1949, 1973, 1979, 1987, 2017, 2027, 2029, 2069, 2081, 2099, 2103, 2129, 2141, 2153, 2199, 2203, 2217, 2221, 2237, 2239, 2243, 2251, 2269, 2271, 2273, 2281, 2293, 2333, 2339, 2341} ∪
      {2347, 2357, 2377, 2381, 2383, 2393, 2399, 2441, 2447, 2477, 2503, 2517, 2543} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 802 = 401
  · exact (h1 n h hiff he b2 b3 b4 b5 hf hc hK b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 b5 hf hc hK b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H3_R1
