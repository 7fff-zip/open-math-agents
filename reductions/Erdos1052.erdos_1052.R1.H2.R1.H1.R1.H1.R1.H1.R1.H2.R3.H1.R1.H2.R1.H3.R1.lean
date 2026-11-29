import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H2.R1.H3.R1
-- Splits step H3 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n = 1 mod 4, a >= 262, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 269 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 257 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   zat3_sieve: a is no odd multiple of any of 206 new values d = 1 mod 2, 263 <= d <= 2953,
--   none of them an odd multiple of a class d <= 257 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (129), a prime dividing both 2^d+1 and some p+1 (11), a square dividing some p+1 (64), a prime dividing both 3^7+1 and some p+1 (2).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 538 = 269.   H2 (OPEN): a mod 538 <> 269.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 10533), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (its sieve lemma),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is bounded when a mod 538 = 269.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 538 = 269 →
    (∀ k ∈ ({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929} ∪
      {933, 937, 941, 967, 971, 977, 991, 993, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1355, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871} ∪
      {1895, 1897, 1915, 1939, 1949, 1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245, 2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341} ∪
      {2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543, 2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} ∪
      {2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 538 <> 269.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 538 ≠ 269 →
    (∀ k ∈ ({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929} ∪
      {933, 937, 941, 967, 971, 977, 991, 993, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1355, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871} ∪
      {1895, 1897, 1915, 1939, 1949, 1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245, 2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341} ∪
      {2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543, 2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} ∪
      {2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 →
    ¬ 11 ∣ padicValNat 2 n →
    ¬ 13 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem zat3_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 263) h  -- d = 263: 5 | 1579+1, 79+1
    rw [show (2:ℕ) ^ 263 = (2 ^ 200) ^ 1 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1579 : 1579 ∈ P := S2 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1579 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 283) h  -- d = 283: 5^2 | 1699+1
    rw [show (2:ℕ) ^ 283 = (2 ^ 200) ^ 1 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1699 : 1699 ∈ P := S2 1699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699 g1699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 293) h  -- d = 293: 7^2 | 587+1
    rw [show (2:ℕ) ^ 293 = (2 ^ 200) ^ 1 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g587 : 587 ∈ P := S2 587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 587 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 337) h  -- d = 337: 5 | 21569+1, 719+1
    rw [show (2:ℕ) ^ 337 = (2 ^ 200) ^ 1 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21569 : 21569 ∈ P := S2 21569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21569 (by norm_num))
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 21569 g21569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21569 g21569 719 g719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 367) h  -- d = 367: 5 | 19819+1, 19+1
    rw [show (2:ℕ) ^ 367 = (2 ^ 200) ^ 1 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19819 : 19819 ∈ P := S2 19819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19819 (by norm_num))
    have g2203 : 2203 ∈ P := S2 2203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2203 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2203 g2203 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19819 g19819 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 397) h  -- d = 397: 5^2 | 13499+1
    rw [show (2:ℕ) ^ 397 = (2 ^ 200) ^ 1 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13499 : 13499 ∈ P := S2 13499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13499 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13499 g13499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 433) h  -- d = 433: 5 | 19979+1, 19+1
    rw [show (2:ℕ) ^ 433 = (2 ^ 200) ^ 2 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837017 (by norm_num))
    have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 439) h  -- d = 439: 7 | 3740281+1, 13+1
    rw [show (2:ℕ) ^ 439 = (2 ^ 200) ^ 2 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3740281 : 3740281 ∈ P := S2 3740281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3740281 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 461) h  -- d = 461: 7^2 | 110641+1
    rw [show (2:ℕ) ^ 461 = (2 ^ 200) ^ 2 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g110641 : 110641 ∈ P := S2 110641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110641 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110641 g110641 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 467) h  -- d = 467: 11 | 16851229+1, 307+1
    rw [show (2:ℕ) ^ 467 = (2 ^ 200) ^ 2 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33702457 : 33702457 ∈ P := S2 33702457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33702457 (by norm_num))
    have g16851229 : 16851229 ∈ P := S1 16851229 (by norm_num) (by norm_num) (hnz (by norm_num)) 33702457 g33702457 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 16851229 g16851229 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16851229 g16851229 307 g307 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 541) h  -- d = 541: 23 | 229+1, 137+1
    rw [show (2:ℕ) ^ 541 = (2 ^ 200) ^ 2 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86561 : 86561 ∈ P := S2 86561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86561 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 86561 g86561 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 557) h  -- d = 557: 5 | 124769+1, 4159+1
    rw [show (2:ℕ) ^ 557 = (2 ^ 200) ^ 2 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124769 : 124769 ∈ P := S2 124769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124769 (by norm_num))
    have g4159 : 4159 ∈ P := S1 4159 (by norm_num) (by norm_num) (hnz (by norm_num)) 124769 g124769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 124769 g124769 4159 g4159 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 587) h  -- d = 587: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 587 = (2 ^ 200) ^ 2 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2769467 : 2769467 ∈ P := S2 2769467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2769467 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 607) h  -- d = 607: 23 | 137+1, 229+1
    rw [show (2:ℕ) ^ 607 = (2 ^ 200) ^ 3 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g115331 : 115331 ∈ P := S2 115331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115331 (by norm_num))
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 115331 g115331 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1373 g1373 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 631) h  -- d = 631: 5 | 8309009+1, 2689+1
    rw [show (2:ℕ) ^ 631 = (2 ^ 200) ^ 3 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8309009 (by norm_num))
    have g2689 : 2689 ∈ P := S1 2689 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 2689 g2689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 641) h  -- d = 641: 137 | 139739+1, 547+1
    rw [show (2:ℕ) ^ 641 = (2 ^ 200) ^ 3 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139739 : 139739 ∈ P := S2 139739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139739 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 139739 g139739 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 647) h  -- d = 647: 5 | 4570409+1, 9021769+1
    rw [show (2:ℕ) ^ 647 = (2 ^ 200) ^ 3 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4570409 : 4570409 ∈ P := S2 4570409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4570409 (by norm_num))
    have g9021769 : 9021769 ∈ P := S2 9021769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9021769 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4570409 g4570409 9021769 g9021769 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 727) h  -- d = 727: 7 | 11633+1, 139+1
    rw [show (2:ℕ) ^ 727 = (2 ^ 200) ^ 3 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11633 : 11633 ∈ P := S2 11633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11633 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 11633 g11633 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11633 g11633 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 743) h  -- d = 743: 5 | 4343579+1, 59+1
    rw [show (2:ℕ) ^ 743 = (2 ^ 200) ^ 3 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4343579 : 4343579 ∈ P := S2 4343579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4343579 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4343579 g4343579 59 g59 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929, 933, 937, 941, 967, 971, 977, 991, 993, 997, 1009} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 751) h  -- d = 751: 11 | 274867+1, 6247+1
    rw [show (2:ℕ) ^ 751 = (2 ^ 200) ^ 3 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274867 (by norm_num))
    have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 6247 g6247 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 787) h  -- d = 787: 7^2 | 97+1
    rw [show (2:ℕ) ^ 787 = (2 ^ 200) ^ 3 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g942827 : 942827 ∈ P := S2 942827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 942827 (by norm_num))
    have g78569 : 78569 ∈ P := S1 78569 (by norm_num) (by norm_num) (hnz (by norm_num)) 942827 g942827 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 78569 g78569 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 813) h  -- d = 813: 7^2 | 112601+1
    rw [show (2:ℕ) ^ 813 = (2 ^ 200) ^ 4 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g450403 : 450403 ∈ P := S2 450403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 450403 (by norm_num))
    have g112601 : 112601 ∈ P := S1 112601 (by norm_num) (by norm_num) (hnz (by norm_num)) 450403 g450403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 112601 g112601 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 821) h  -- d = 821: 5 | 6569+1, 19+1
    rw [show (2:ℕ) ^ 821 = (2 ^ 200) ^ 4 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6569 : 6569 ∈ P := S2 6569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6569 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569 g6569 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6569 g6569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 823) h  -- d = 823: 7 | 158017+1, 83+1
    rw [show (2:ℕ) ^ 823 = (2 ^ 200) ^ 4 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g316033 : 316033 ∈ P := S2 316033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 316033 (by norm_num))
    have g158017 : 158017 ∈ P := S1 158017 (by norm_num) (by norm_num) (hnz (by norm_num)) 316033 g316033 (by norm_num)
    have g11287 : 11287 ∈ P := S1 11287 (by norm_num) (by norm_num) (hnz (by norm_num)) 158017 g158017 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 11287 g11287 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 158017 g158017 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 843) h  -- d = 843: 7^2 | 5879+1
    rw [show (2:ℕ) ^ 843 = (2 ^ 200) ^ 4 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28383811 : 28383811 ∈ P := S2 28383811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28383811 (by norm_num))
    have g5879 : 5879 ∈ P := S1 5879 (by norm_num) (by norm_num) (hnz (by norm_num)) 28383811 g28383811 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5879 g5879 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 859) h  -- d = 859: 5^2 | 499+1
    rw [show (2:ℕ) ^ 859 = (2 ^ 200) ^ 4 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4045891 : 4045891 ∈ P := S2 4045891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4045891 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4045891 g4045891 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 919) h  -- d = 919: 5^2 | 118799+1
    rw [show (2:ℕ) ^ 919 = (2 ^ 200) ^ 4 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14968673 : 14968673 ∈ P := S2 14968673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14968673 (by norm_num))
    have g118799 : 118799 ∈ P := S1 118799 (by norm_num) (by norm_num) (hnz (by norm_num)) 14968673 g14968673 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 118799 g118799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 921) h  -- d = 921: 7 | 24365977+1, 13+1
    rw [show (2:ℕ) ^ 921 = (2 ^ 200) ^ 4 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24365977 : 24365977 ∈ P := S2 24365977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24365977 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 24365977 g24365977 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24365977 g24365977 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 929) h  -- d = 929: 5 | 19+1, 1619+1
    rw [show (2:ℕ) ^ 929 = (2 ^ 200) ^ 4 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8243947 : 8243947 ∈ P := S2 8243947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8243947 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 (by norm_num)
    have g1619 : 1619 ∈ P := S1 1619 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243947 g8243947 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1619 g1619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 933) h  -- d = 933: 19^2 | 30323+1
    rw [show (2:ℕ) ^ 933 = (2 ^ 200) ^ 4 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g121291 : 121291 ∈ P := S2 121291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 121291 (by norm_num))
    have g30323 : 30323 ∈ P := S1 30323 (by norm_num) (by norm_num) (hnz (by norm_num)) 121291 g121291 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 30323 g30323 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 937) h  -- d = 937: 5 | 20795779+1, 40172939+1
    rw [show (2:ℕ) ^ 937 = (2 ^ 200) ^ 4 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20795779 : 20795779 ∈ P := S2 20795779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20795779 (by norm_num))
    have g40172939 : 40172939 ∈ P := S2 40172939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40172939 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20795779 g20795779 40172939 g40172939 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 941) h  -- d = 941: 5 | 1738969+1, 19+1
    rw [show (2:ℕ) ^ 941 = (2 ^ 200) ^ 4 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1738969 : 1738969 ∈ P := S2 1738969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1738969 (by norm_num))
    have g173897 : 173897 ∈ P := S1 173897 (by norm_num) (by norm_num) (hnz (by norm_num)) 1738969 g1738969 (by norm_num)
    have g9661 : 9661 ∈ P := S1 9661 (by norm_num) (by norm_num) (hnz (by norm_num)) 173897 g173897 (by norm_num)
    have g4831 : 4831 ∈ P := S1 4831 (by norm_num) (by norm_num) (hnz (by norm_num)) 9661 g9661 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4831 g4831 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1738969 g1738969 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 967) h  -- d = 967: 23 | 4691+1, 137+1
    rw [show (2:ℕ) ^ 967 = (2 ^ 200) ^ 4 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g440953 : 440953 ∈ P := S2 440953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440953 (by norm_num))
    have g4691 : 4691 ∈ P := S1 4691 (by norm_num) (by norm_num) (hnz (by norm_num)) 440953 g440953 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4691 g4691 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 971) h  -- d = 971: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 971 = (2 ^ 200) ^ 4 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g495211 : 495211 ∈ P := S2 495211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 495211 (by norm_num))
    have g123803 : 123803 ∈ P := S1 123803 (by norm_num) (by norm_num) (hnz (by norm_num)) 495211 g495211 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 123803 g123803 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 977) h  -- d = 977: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 977 = (2 ^ 200) ^ 4 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7817 : 7817 ∈ P := S2 7817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7817 (by norm_num))
    have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 7817 g7817 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g7128193 : 7128193 ∈ P := S2 7128193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7128193 (by norm_num))
    have g3564097 : 3564097 ∈ P := S1 3564097 (by norm_num) (by norm_num) (hnz (by norm_num)) 7128193 g7128193 (by norm_num)
    have g41443 : 41443 ∈ P := S1 41443 (by norm_num) (by norm_num) (hnz (by norm_num)) 3564097 g3564097 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41443 g41443 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 991) h  -- d = 991: 5 | 3060209+1, 1229+1
    rw [show (2:ℕ) ^ 991 = (2 ^ 200) ^ 4 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3060209 : 3060209 ∈ P := S2 3060209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3060209 (by norm_num))
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3060209 g3060209 1229 g1229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 993) h  -- d = 993: 17 | 883+1, 1291+1
    rw [show (2:ℕ) ^ 993 = (2 ^ 200) ^ 4 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5297 : 5297 ∈ P := S2 5297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5297 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
    have g25819 : 25819 ∈ P := S2 25819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25819 (by norm_num))
    have g1291 : 1291 ∈ P := S1 1291 (by norm_num) (by norm_num) (hnz (by norm_num)) 25819 g25819 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 883 g883 1291 g1291 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 997) h  -- d = 997: 23 | 27557081+1, 137+1
    rw [show (2:ℕ) ^ 997 = (2 ^ 200) ^ 4 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27557081 : 27557081 ∈ P := S2 27557081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27557081 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27557081 g27557081 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1009) h  -- d = 1009: 11 | 962587+1, 131+1
    rw [show (2:ℕ) ^ 1009 = (2 ^ 200) ^ 5 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g962587 : 962587 ∈ P := S2 962587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 962587 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1013) h  -- d = 1013: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 1013 = (2 ^ 200) ^ 5 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2027 : 2027 ∈ P := S2 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2027 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1021) h  -- d = 1021: 5 | 18379+1, 919+1
    rw [show (2:ℕ) ^ 1021 = (2 ^ 200) ^ 5 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18379 : 18379 ∈ P := S2 18379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18379 (by norm_num))
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 18379 g18379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18379 g18379 919 g919 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1041) h  -- d = 1041: 5 | 29+1, 139+1
    rw [show (2:ℕ) ^ 1041 = (2 ^ 200) ^ 5 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2083 : 2083 ∈ P := S2 2083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2083 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 2083 g2083 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    have g14865481 : 14865481 ∈ P := S2 14865481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14865481 (by norm_num))
    have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 14865481 g14865481 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1049) h  -- d = 1049: 5^2 | 2099+1
    rw [show (2:ℕ) ^ 1049 = (2 ^ 200) ^ 5 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2099 : 2099 ∈ P := S2 2099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099 g2099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1093) h  -- d = 1093: 11 | 306041+1, 43+1
    rw [show (2:ℕ) ^ 1093 = (2 ^ 200) ^ 5 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g306041 : 306041 ∈ P := S2 306041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 306041 (by norm_num))
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 306041 g306041 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1097) h  -- d = 1097: 13^2 | 1237417+1
    rw [show (2:ℕ) ^ 1097 = (2 ^ 200) ^ 5 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 97 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1237417 : 1237417 ∈ P := S2 1237417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1237417 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237417 g1237417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1151) h  -- d = 1151: 7 | 307+1, 13+1
    rw [show (2:ℕ) ^ 1151 = (2 ^ 200) ^ 5 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9209 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
    have g264731 : 264731 ∈ P := S2 264731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264731 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 264731 g264731 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1153) h  -- d = 1153: 137 | 27673+1, 547+1
    rw [show (2:ℕ) ^ 1153 = (2 ^ 200) ^ 5 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27673 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 547 g547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1167) h  -- d = 1167: 23 | 9337+1, 137+1
    rw [show (2:ℕ) ^ 1167 = (2 ^ 200) ^ 5 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9337 : 9337 ∈ P := S2 9337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9337 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 9337 g9337 137 g137 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1223) h  -- d = 1223: 5 | 594379+1, 19+1
    rw [show (2:ℕ) ^ 1223 = (2 ^ 200) ^ 6 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 594379 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1227) h  -- d = 1227: 5^2 | 2422099+1
    rw [show (2:ℕ) ^ 1227 = (2 ^ 200) ^ 6 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2422099 : 2422099 ∈ P := S2 2422099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2422099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2422099 g2422099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1237) h  -- d = 1237: 5^2 | 3299+1
    rw [show (2:ℕ) ^ 1237 = (2 ^ 200) ^ 6 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19793 (by norm_num))
    have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1249) h  -- d = 1249: 5 | 3539+1, 59+1
    rw [show (2:ℕ) ^ 1249 = (2 ^ 200) ^ 6 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42467 (by norm_num))
    have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1257) h  -- d = 1257: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 1257 = (2 ^ 200) ^ 6 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20113 : 20113 ∈ P := S2 20113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20113 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 20113 g20113 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 20113 g20113 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1277) h  -- d = 1277: 5 | 19+1, 439+1
    rw [show (2:ℕ) ^ 1277 = (2 ^ 200) ^ 6 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3432577 : 3432577 ∈ P := S2 3432577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3432577 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432577 g3432577 (by norm_num)
    have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432577 g3432577 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 439 g439 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1289) h  -- d = 1289: 5^2 | 499+1
    rw [show (2:ℕ) ^ 1289 = (2 ^ 200) ^ 6 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30937 : 30937 ∈ P := S2 30937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30937 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 30937 g30937 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1319) h  -- d = 1319: 5^2 | 1399+1
    rw [show (2:ℕ) ^ 1319 = (2 ^ 200) ^ 6 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11142913 : 11142913 ∈ P := S2 11142913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11142913 (by norm_num))
    have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
    have g33563 : 33563 ∈ P := S1 33563 (by norm_num) (by norm_num) (hnz (by norm_num)) 5571457 g5571457 (by norm_num)
    have g2797 : 2797 ∈ P := S1 2797 (by norm_num) (by norm_num) (hnz (by norm_num)) 33563 g33563 (by norm_num)
    have g1399 : 1399 ∈ P := S1 1399 (by norm_num) (by norm_num) (hnz (by norm_num)) 2797 g2797 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1399 g1399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1327) h  -- d = 1327: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 1327 = (2 ^ 200) ^ 6 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7963 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1329, 1345, 1355, 1361, 1367, 1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1329) h  -- d = 1329: 5 | 2659+1, 19+1
    rw [show (2:ℕ) ^ 1329 = (2 ^ 200) ^ 6 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2659 : 2659 ∈ P := S2 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2659 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2659 g2659 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2659 g2659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1345) h  -- d = 1345: 5 | 79+1, 139+1
    rw [show (2:ℕ) ^ 1345 = (2 ^ 200) ^ 6 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2679241 : 2679241 ∈ P := S2 2679241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2679241 (by norm_num))
    have g21961 : 21961 ∈ P := S1 21961 (by norm_num) (by norm_num) (hnz (by norm_num)) 2679241 g2679241 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 21961 g21961 (by norm_num)
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 21961 g21961 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1355) h  -- d = 1355: 11 | 2^1355+1, 1627+1
    rw [show (2:ℕ) ^ 1355 = (2 ^ 200) ^ 6 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 155 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1627 : 1627 ∈ P := S2 1627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1627 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 1627 g1627 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1361) h  -- d = 1361: 11^2 | 10889+1
    rw [show (2:ℕ) ^ 1361 = (2 ^ 200) ^ 6 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10889 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1367) h  -- d = 1367: 5 | 688969+1, 29+1
    rw [show (2:ℕ) ^ 1367 = (2 ^ 200) ^ 6 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g688969 : 688969 ∈ P := S2 688969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 688969 (by norm_num))
    have g68897 : 68897 ∈ P := S1 68897 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 (by norm_num)
    have g11483 : 11483 ∈ P := S1 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) 68897 g68897 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 688969 g688969 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1399) h  -- d = 1399: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 1399 = (2 ^ 200) ^ 6 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33577 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1451) h  -- d = 1451: 7 | 8707+1, 13+1
    rw [show (2:ℕ) ^ 1451 = (2 ^ 200) ^ 7 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8707 : 8707 ∈ P := S2 8707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8707 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8707 g8707 13 g13 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1487) h  -- d = 1487: 5 | 109+1, 19+1
    rw [show (2:ℕ) ^ 1487 = (2 ^ 200) ^ 7 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g321193 : 321193 ∈ P := S2 321193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321193 (by norm_num))
    have g3917 : 3917 ∈ P := S1 3917 (by norm_num) (by norm_num) (hnz (by norm_num)) 321193 g321193 (by norm_num)
    have g653 : 653 ∈ P := S1 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 3917 g3917 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 653 g653 (by norm_num)
    have g5112307 : 5112307 ∈ P := S2 5112307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5112307 (by norm_num))
    have g75181 : 75181 ∈ P := S1 75181 (by norm_num) (by norm_num) (hnz (by norm_num)) 5112307 g5112307 (by norm_num)
    have g37591 : 37591 ∈ P := S1 37591 (by norm_num) (by norm_num) (hnz (by norm_num)) 75181 g75181 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 37591 g37591 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1493) h  -- d = 1493: 5^2 | 391249+1
    rw [show (2:ℕ) ^ 1493 = (2 ^ 200) ^ 7 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14084963 : 14084963 ∈ P := S2 14084963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14084963 (by norm_num))
    have g391249 : 391249 ∈ P := S1 391249 (by norm_num) (by norm_num) (hnz (by norm_num)) 14084963 g14084963 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391249 g391249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1499) h  -- d = 1499: 17 | 2447+1, 67+1
    rw [show (2:ℕ) ^ 1499 = (2 ^ 200) ^ 7 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2143571 : 2143571 ∈ P := S2 2143571 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2143571 (by norm_num))
    have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143571 g2143571 (by norm_num)
    have g44971 : 44971 ∈ P := S2 44971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44971 (by norm_num))
    have g11243 : 11243 ∈ P := S1 11243 (by norm_num) (by norm_num) (hnz (by norm_num)) 44971 g44971 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 11243 g11243 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 937 g937 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2447 g2447 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1509) h  -- d = 1509: 7^2 | 20127043+1
    rw [show (2:ℕ) ^ 1509 = (2 ^ 200) ^ 7 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20127043 : 20127043 ∈ P := S2 20127043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20127043 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20127043 g20127043 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1527) h  -- d = 1527: 5 | 1019+1, 139+1
    rw [show (2:ℕ) ^ 1527 = (2 ^ 200) ^ 7 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1019 : 1019 ∈ P := S2 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1019 (by norm_num))
    have g1062793 : 1062793 ∈ P := S2 1062793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1062793 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 1062793 g1062793 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1531) h  -- d = 1531: 547 | 3^7+1, 1093+1
    rw [show (2:ℕ) ^ 1531 = (2 ^ 200) ^ 7 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24260227 : 24260227 ∈ P := S2 24260227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24260227 (by norm_num))
    have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 24260227 g24260227 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1093 g1093 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1535) h  -- d = 1535: 7^2 | 1363081+1
    rw [show (2:ℕ) ^ 1535 = (2 ^ 200) ^ 7 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 135 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1363081 : 1363081 ∈ P := S2 1363081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1363081 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1363081 g1363081 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1555) h  -- d = 1555: 11 | 2^1555+1, 21911+1
    rw [show (2:ℕ) ^ 1555 = (2 ^ 200) ^ 7 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 155 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16915291 : 16915291 ∈ P := S2 16915291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16915291 (by norm_num))
    have g21911 : 21911 ∈ P := S1 21911 (by norm_num) (by norm_num) (hnz (by norm_num)) 16915291 g16915291 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 21911 g21911 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1565) h  -- d = 1565: 13 | 1032901+1, 39727+1
    rw [show (2:ℕ) ^ 1565 = (2 ^ 200) ^ 7 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2065801 : 2065801 ∈ P := S2 2065801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2065801 (by norm_num))
    have g1032901 : 1032901 ∈ P := S1 1032901 (by norm_num) (by norm_num) (hnz (by norm_num)) 2065801 g2065801 (by norm_num)
    have g39727 : 39727 ∈ P := S1 39727 (by norm_num) (by norm_num) (hnz (by norm_num)) 1032901 g1032901 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1032901 g1032901 39727 g39727 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1567) h  -- d = 1567: 7^2 | 2351+1
    rw [show (2:ℕ) ^ 1567 = (2 ^ 200) ^ 7 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9403 : 9403 ∈ P := S2 9403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9403 (by norm_num))
    have g2351 : 2351 ∈ P := S1 2351 (by norm_num) (by norm_num) (hnz (by norm_num)) 9403 g9403 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2351 g2351 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1569) h  -- d = 1569: 11 | 36667531+1, 43+1
    rw [show (2:ℕ) ^ 1569 = (2 ^ 200) ^ 7 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36667531 : 36667531 ∈ P := S2 36667531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36667531 (by norm_num))
    have g12553 : 12553 ∈ P := S2 12553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12553 (by norm_num))
    have g6277 : 6277 ∈ P := S1 6277 (by norm_num) (by norm_num) (hnz (by norm_num)) 12553 g12553 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 6277 g6277 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 36667531 g36667531 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1571) h  -- d = 1571: 5 | 12569+1, 419+1
    rw [show (2:ℕ) ^ 1571 = (2 ^ 200) ^ 7 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12569 : 12569 ∈ P := S2 12569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12569 (by norm_num))
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12569 g12569 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1579) h  -- d = 1579: 7^2 | 97+1
    rw [show (2:ℕ) ^ 1579 = (2 ^ 200) ^ 7 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34739 : 34739 ∈ P := S2 34739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34739 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 34739 g34739 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1609) h  -- d = 1609: 5^2 | 149+1
    rw [show (2:ℕ) ^ 1609 = (2 ^ 200) ^ 8 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16091 : 16091 ∈ P := S2 16091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16091 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 16091 g16091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)

theorem zat3_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871, 1895, 1897, 1915, 1939, 1949} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1655) h  -- d = 1655: 13 | 9931+1, 883+1
    rw [show (2:ℕ) ^ 1655 = (2 ^ 200) ^ 8 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9931 : 9931 ∈ P := S2 9931 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9931 (by norm_num))
    have g5297 : 5297 ∈ P := S2 5297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5297 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 9931 g9931 883 g883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1667) h  -- d = 1667: 23 | 6064547+1, 137+1
    rw [show (2:ℕ) ^ 1667 = (2 ^ 200) ^ 8 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6064547 : 6064547 ∈ P := S2 6064547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6064547 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6064547 g6064547 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1707) h  -- d = 1707: 11 | 197+1, 43+1
    rw [show (2:ℕ) ^ 1707 = (2 ^ 200) ^ 8 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10243 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 (by norm_num)
    have g81937 : 81937 ∈ P := S2 81937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81937 (by norm_num))
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 81937 g81937 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1721) h  -- d = 1721: 7 | 2533313+1, 13+1
    rw [show (2:ℕ) ^ 1721 = (2 ^ 200) ^ 8 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2533313 : 2533313 ∈ P := S2 2533313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533313 (by norm_num))
    have g60317 : 60317 ∈ P := S1 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 (by norm_num)
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1117 g1117 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533313 g2533313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1731) h  -- d = 1731: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 1731 = (2 ^ 200) ^ 8 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g75011 : 75011 ∈ P := S2 75011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75011 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 75011 g75011 (by norm_num)
    have g17614657 : 17614657 ∈ P := S2 17614657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17614657 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 17614657 g17614657 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1733) h  -- d = 1733: 17^2 | 3467+1
    rw [show (2:ℕ) ^ 1733 = (2 ^ 200) ^ 8 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3467 : 3467 ∈ P := S2 3467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3467 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3467 g3467 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1735) h  -- d = 1735: 11 | 2^1735+1, 166561+1
    rw [show (2:ℕ) ^ 1735 = (2 ^ 200) ^ 8 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 135 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g166561 : 166561 ∈ P := S2 166561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 166561 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 166561 g166561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1745) h  -- d = 1745: 7^2 | 97+1
    rw [show (2:ℕ) ^ 1745 = (2 ^ 200) ^ 8 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3491 : 3491 ∈ P := S2 3491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3491 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 3491 g3491 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1765) h  -- d = 1765: 13^2 | 31771+1
    rw [show (2:ℕ) ^ 1765 = (2 ^ 200) ^ 8 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31771 : 31771 ∈ P := S2 31771 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31771 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 31771 g31771 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1779) h  -- d = 1779: 5 | 39139+1, 19+1
    rw [show (2:ℕ) ^ 1779 = (2 ^ 200) ^ 8 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39139 : 39139 ∈ P := S2 39139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39139 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 39139 g39139 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 39139 g39139 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1789) h  -- d = 1789: 7 | 42937+1, 318443+1
    rw [show (2:ℕ) ^ 1789 = (2 ^ 200) ^ 8 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42937 : 42937 ∈ P := S2 42937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42937 (by norm_num))
    have g318443 : 318443 ∈ P := S2 318443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318443 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42937 g42937 318443 g318443 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1795) h  -- d = 1795: 5^2 | 449+1
    rw [show (2:ℕ) ^ 1795 = (2 ^ 200) ^ 8 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 195 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10771 : 10771 ∈ P := S2 10771 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10771 (by norm_num))
    have g2693 : 2693 ∈ P := S1 2693 (by norm_num) (by norm_num) (hnz (by norm_num)) 10771 g10771 (by norm_num)
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2693 g2693 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1803) h  -- d = 1803: 11^2 | 5807+1
    rw [show (2:ℕ) ^ 1803 = (2 ^ 200) ^ 9 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16573177 : 16573177 ∈ P := S2 16573177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16573177 (by norm_num))
    have g5807 : 5807 ∈ P := S1 5807 (by norm_num) (by norm_num) (hnz (by norm_num)) 16573177 g16573177 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5807 g5807 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1823) h  -- d = 1823: 547 | 3^7+1, 10939+1
    rw [show (2:ℕ) ^ 1823 = (2 ^ 200) ^ 9 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 23 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10939 : 10939 ∈ P := S2 10939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10939 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 10939 g10939 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1871) h  -- d = 1871: 11 | 1313443+1, 439+1
    rw [show (2:ℕ) ^ 1871 = (2 ^ 200) ^ 9 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1313443 : 1313443 ∈ P := S2 1313443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1313443 (by norm_num))
    have g29851 : 29851 ∈ P := S1 29851 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 29851 g29851 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1313443 g1313443 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1895) h  -- d = 1895: 137 | 547+1, 22741+1
    rw [show (2:ℕ) ^ 1895 = (2 ^ 200) ^ 9 * 2 ^ 95 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 95 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g45481 : 45481 ∈ P := S2 45481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45481 (by norm_num))
    have g22741 : 22741 ∈ P := S1 22741 (by norm_num) (by norm_num) (hnz (by norm_num)) 45481 g45481 (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 22741 g22741 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1897) h  -- d = 1897: 11 | 43+1, 1627+1
    rw [show (2:ℕ) ^ 1897 = (2 ^ 200) ^ 9 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 97 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g1627 : 1627 ∈ P := S2 1627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1627 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1627 g1627 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1915) h  -- d = 1915: 13^2 | 11491+1
    rw [show (2:ℕ) ^ 1915 = (2 ^ 200) ^ 9 * 2 ^ 115 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 115 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11491 : 11491 ∈ P := S2 11491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11491 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 11491 g11491 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1939) h  -- d = 1939: 11 | 43+1, 325753+1
    rw [show (2:ℕ) ^ 1939 = (2 ^ 200) ^ 9 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g325753 : 325753 ∈ P := S2 325753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325753 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 325753 g325753 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1949) h  -- d = 1949: 5 | 1251259+1, 79+1
    rw [show (2:ℕ) ^ 1949 = (2 ^ 200) ^ 9 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1251259 : 1251259 ∈ P := S2 1251259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1251259 (by norm_num))
    have g62563 : 62563 ∈ P := S1 62563 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 (by norm_num)
    have g15641 : 15641 ∈ P := S1 15641 (by norm_num) (by norm_num) (hnz (by norm_num)) 62563 g62563 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 15641 g15641 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1251259 g1251259 79 g79 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1967) h  -- d = 1967: 47 | 563+1, 106219+1
    rw [show (2:ℕ) ^ 1967 = (2 ^ 200) ^ 9 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g563 : 563 ∈ P := S2 563 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 563 (by norm_num))
    have g106219 : 106219 ∈ P := S2 106219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106219 (by norm_num))
    exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 563 g563 106219 g106219 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1973) h  -- d = 1973: 5^2 | 1235099+1
    rw [show (2:ℕ) ^ 1973 = (2 ^ 200) ^ 9 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1235099 : 1235099 ∈ P := S2 1235099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1235099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1235099 g1235099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2017) h  -- d = 2017: 7 | 17785907+1, 433+1
    rw [show (2:ℕ) ^ 2017 = (2 ^ 200) ^ 10 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17785907 : 17785907 ∈ P := S2 17785907 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17785907 (by norm_num))
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17785907 g17785907 433 g433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2027) h  -- d = 2027: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 2027 = (2 ^ 200) ^ 10 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12163 : 12163 ∈ P := S2 12163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12163 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 12163 g12163 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2029) h  -- d = 2029: 11 | 240437+1, 43+1
    rw [show (2:ℕ) ^ 2029 = (2 ^ 200) ^ 10 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g961747 : 961747 ∈ P := S2 961747 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 961747 (by norm_num))
    have g240437 : 240437 ∈ P := S1 240437 (by norm_num) (by norm_num) (hnz (by norm_num)) 961747 g961747 (by norm_num)
    have g3019153 : 3019153 ∈ P := S2 3019153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3019153 (by norm_num))
    have g22531 : 22531 ∈ P := S1 22531 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019153 g3019153 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 22531 g22531 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 240437 g240437 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2045) h  -- d = 2045: 11 | 2^2045+1, 4091+1
    rw [show (2:ℕ) ^ 2045 = (2 ^ 200) ^ 10 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 45 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4091 : 4091 ∈ P := S2 4091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4091 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 4091 g4091 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2069) h  -- d = 2069: 5 | 4139+1, 89+1
    rw [show (2:ℕ) ^ 2069 = (2 ^ 200) ^ 10 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4139 : 4139 ∈ P := S2 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4139 (by norm_num))
    have g16553 : 16553 ∈ P := S2 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16553 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2081) h  -- d = 2081: 5^2 | 16649+1
    rw [show (2:ℕ) ^ 2081 = (2 ^ 200) ^ 10 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16649 : 16649 ∈ P := S2 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2095) h  -- d = 2095: 19 | 37+1, 151+1
    rw [show (2:ℕ) ^ 2095 = (2 ^ 200) ^ 10 * 2 ^ 95 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 95 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33521 : 33521 ∈ P := S2 33521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33521 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 33521 g33521 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 33521 g33521 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 151 g151 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2105) h  -- d = 2105: 7 | 13+1, 17191+1
    rw [show (2:ℕ) ^ 2105 = (2 ^ 200) ^ 10 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 105 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 (by norm_num)
    have g206291 : 206291 ∈ P := S2 206291 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206291 (by norm_num))
    have g17191 : 17191 ∈ P := S1 17191 (by norm_num) (by norm_num) (hnz (by norm_num)) 206291 g206291 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 17191 g17191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2149) h  -- d = 2149: 5 | 1959889+1, 278819+1
    rw [show (2:ℕ) ^ 2149 = (2 ^ 200) ^ 10 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1959889 : 1959889 ∈ P := S2 1959889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1959889 (by norm_num))
    have g21747881 : 21747881 ∈ P := S2 21747881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21747881 (by norm_num))
    have g278819 : 278819 ∈ P := S1 278819 (by norm_num) (by norm_num) (hnz (by norm_num)) 21747881 g21747881 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1959889 g1959889 278819 g278819 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2153) h  -- d = 2153: 5^2 | 4340449+1
    rw [show (2:ℕ) ^ 2153 = (2 ^ 200) ^ 10 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4340449 : 4340449 ∈ P := S2 4340449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4340449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4340449 g4340449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2155) h  -- d = 2155: 5 | 4789+1, 479+1
    rw [show (2:ℕ) ^ 2155 = (2 ^ 200) ^ 10 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 155 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86201 : 86201 ∈ P := S2 86201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86201 (by norm_num))
    have g4789 : 4789 ∈ P := S1 4789 (by norm_num) (by norm_num) (hnz (by norm_num)) 86201 g86201 (by norm_num)
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 4789 g4789 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4789 g4789 479 g479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2157) h  -- d = 2157: 5 | 29+1, 8629+1
    rw [show (2:ℕ) ^ 2157 = (2 ^ 200) ^ 10 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21608827 : 21608827 ∈ P := S2 21608827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21608827 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 21608827 g21608827 (by norm_num)
    have g34513 : 34513 ∈ P := S2 34513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34513 (by norm_num))
    have g17257 : 17257 ∈ P := S1 17257 (by norm_num) (by norm_num) (hnz (by norm_num)) 34513 g34513 (by norm_num)
    have g8629 : 8629 ∈ P := S1 8629 (by norm_num) (by norm_num) (hnz (by norm_num)) 17257 g17257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 8629 g8629 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2177) h  -- d = 2177: 11^2 | 2903+1
    rw [show (2:ℕ) ^ 2177 = (2 ^ 200) ^ 10 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17417 : 17417 ∈ P := S2 17417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17417 (by norm_num))
    have g2903 : 2903 ∈ P := S1 2903 (by norm_num) (by norm_num) (hnz (by norm_num)) 17417 g17417 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2903 g2903 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2191) h  -- d = 2191: 11 | 43+1, 12781+1
    rw [show (2:ℕ) ^ 2191 = (2 ^ 200) ^ 10 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g153371 : 153371 ∈ P := S2 153371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153371 (by norm_num))
    have g12781 : 12781 ∈ P := S1 12781 (by norm_num) (by norm_num) (hnz (by norm_num)) 153371 g153371 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 12781 g12781 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2199) h  -- d = 2199: 5 | 1037929+1, 19+1
    rw [show (2:ℕ) ^ 2199 = (2 ^ 200) ^ 10 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1037929 : 1037929 ∈ P := S2 1037929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1037929 (by norm_num))
    have g1350187 : 1350187 ∈ P := S2 1350187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1350187 (by norm_num))
    have g48221 : 48221 ∈ P := S1 48221 (by norm_num) (by norm_num) (hnz (by norm_num)) 1350187 g1350187 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 48221 g48221 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1037929 g1037929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2215) h  -- d = 2215: 11 | 2^2215+1, 131+1
    rw [show (2:ℕ) ^ 2215 = (2 ^ 200) ^ 11 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 15 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48731 : 48731 ∈ P := S2 48731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48731 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 48731 g48731 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 131 g131 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2217) h  -- d = 2217: 5^2 | 2699+1
    rw [show (2:ℕ) ^ 2217 = (2 ^ 200) ^ 11 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124153 : 124153 ∈ P := S2 124153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124153 (by norm_num))
    have g2699 : 2699 ∈ P := S1 2699 (by norm_num) (by norm_num) (hnz (by norm_num)) 124153 g124153 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2699 g2699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2221) h  -- d = 2221: 5^2 | 1999+1
    rw [show (2:ℕ) ^ 2221 = (2 ^ 200) ^ 11 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39979 : 39979 ∈ P := S2 39979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39979 (by norm_num))
    have g1999 : 1999 ∈ P := S1 1999 (by norm_num) (by norm_num) (hnz (by norm_num)) 39979 g39979 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1999 g1999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2239) h  -- d = 2239: 5 | 29+1, 109+1
    rw [show (2:ℕ) ^ 2239 = (2 ^ 200) ^ 11 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107473 : 107473 ∈ P := S2 107473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107473 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 107473 g107473 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2243) h  -- d = 2243: 5^2 | 3445249+1
    rw [show (2:ℕ) ^ 2243 = (2 ^ 200) ^ 11 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6890497 : 6890497 ∈ P := S2 6890497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6890497 (by norm_num))
    have g3445249 : 3445249 ∈ P := S1 3445249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6890497 g6890497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3445249 g3445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2245) h  -- d = 2245: 11 | 2^2245+1, 43+1
    rw [show (2:ℕ) ^ 2245 = (2 ^ 200) ^ 11 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 45 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4332851 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 43 g43 (by norm_num)

theorem zat3_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2251) h  -- d = 2251: 23 | 36017+1, 137+1
    rw [show (2:ℕ) ^ 2251 = (2 ^ 200) ^ 11 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36017 : 36017 ∈ P := S2 36017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36017 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 36017 g36017 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2269) h  -- d = 2269: 23 | 10659763+1, 137+1
    rw [show (2:ℕ) ^ 2269 = (2 ^ 200) ^ 11 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10659763 : 10659763 ∈ P := S2 10659763 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10659763 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 10659763 g10659763 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2271) h  -- d = 2271: 5 | 18169+1, 79+1
    rw [show (2:ℕ) ^ 2271 = (2 ^ 200) ^ 11 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S2 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2273) h  -- d = 2273: 5 | 379+1, 19+1
    rw [show (2:ℕ) ^ 2273 = (2 ^ 200) ^ 11 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4547 : 4547 ∈ P := S2 4547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4547 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 4547 g4547 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2285) h  -- d = 2285: 7 | 41131+1, 13+1
    rw [show (2:ℕ) ^ 2285 = (2 ^ 200) ^ 11 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41131 : 41131 ∈ P := S2 41131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41131 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41131 g41131 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41131 g41131 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2293) h  -- d = 2293: 5 | 12625259+1, 29+1
    rw [show (2:ℕ) ^ 2293 = (2 ^ 200) ^ 11 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12625259 : 12625259 ∈ P := S2 12625259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12625259 (by norm_num))
    have g210421 : 210421 ∈ P := S1 210421 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 (by norm_num)
    have g105211 : 105211 ∈ P := S1 105211 (by norm_num) (by norm_num) (hnz (by norm_num)) 210421 g210421 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 105211 g105211 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12625259 g12625259 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2307) h  -- d = 2307: 53^2 | 303371+1
    rw [show (2:ℕ) ^ 2307 = (2 ^ 200) ^ 11 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1213483 : 1213483 ∈ P := S2 1213483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1213483 (by norm_num))
    have g303371 : 303371 ∈ P := S1 303371 (by norm_num) (by norm_num) (hnz (by norm_num)) 1213483 g1213483 (by norm_num)
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 303371 g303371 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2317) h  -- d = 2317: 17 | 883+1, 271+1
    rw [show (2:ℕ) ^ 2317 = (2 ^ 200) ^ 11 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5297 : 5297 ∈ P := S2 5297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5297 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
    have g92681 : 92681 ∈ P := S2 92681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92681 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 92681 g92681 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 883 g883 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2333) h  -- d = 2333: 7^2 | 1287817+1
    rw [show (2:ℕ) ^ 2333 = (2 ^ 200) ^ 11 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1287817 : 1287817 ∈ P := S2 1287817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1287817 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1287817 g1287817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2341) h  -- d = 2341: 7^2 | 3037+1
    rw [show (2:ℕ) ^ 2341 = (2 ^ 200) ^ 11 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g224737 : 224737 ∈ P := S2 224737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224737 (by norm_num))
    have g3037 : 3037 ∈ P := S1 3037 (by norm_num) (by norm_num) (hnz (by norm_num)) 224737 g224737 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3037 g3037 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2383) h  -- d = 2383: 7 | 181+1, 13+1
    rw [show (2:ℕ) ^ 2383 = (2 ^ 200) ^ 11 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57193 : 57193 ∈ P := S2 57193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57193 (by norm_num))
    have g28597 : 28597 ∈ P := S1 28597 (by norm_num) (by norm_num) (hnz (by norm_num)) 57193 g57193 (by norm_num)
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 28597 g28597 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2391) h  -- d = 2391: 17 | 14347+1, 16829+1
    rw [show (2:ℕ) ^ 2391 = (2 ^ 200) ^ 11 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14347 : 14347 ∈ P := S2 14347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14347 (by norm_num))
    have g875107 : 875107 ∈ P := S2 875107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 875107 (by norm_num))
    have g16829 : 16829 ∈ P := S1 16829 (by norm_num) (by norm_num) (hnz (by norm_num)) 875107 g875107 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 14347 g14347 16829 g16829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2399) h  -- d = 2399: 5 | 3531329+1, 29+1
    rw [show (2:ℕ) ^ 2399 = (2 ^ 200) ^ 11 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3531329 : 3531329 ∈ P := S2 3531329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3531329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3531329 g3531329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2435) h  -- d = 2435: 5 | 19+1, 769+1
    rw [show (2:ℕ) ^ 2435 = (2 ^ 200) ^ 12 * 2 ^ 35 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 35 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g58441 : 58441 ∈ P := S2 58441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58441 (by norm_num))
    have g29221 : 29221 ∈ P := S1 29221 (by norm_num) (by norm_num) (hnz (by norm_num)) 58441 g58441 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 29221 g29221 (by norm_num)
    have g769 : 769 ∈ P := S1 769 (by norm_num) (by norm_num) (hnz (by norm_num)) 29221 g29221 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 769 g769 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2471) h  -- d = 2471: 43 | 2^2471+1, 12824491+1
    rw [show (2:ℕ) ^ 2471 = (2 ^ 200) ^ 12 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12824491 : 12824491 ∈ P := S2 12824491 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12824491 (by norm_num))
    exact S4 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num)) 12824491 g12824491 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2477) h  -- d = 2477: 5 | 1789+1, 269+1
    rw [show (2:ℕ) ^ 2477 = (2 ^ 200) ^ 12 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64403 : 64403 ∈ P := S2 64403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64403 (by norm_num))
    have g1789 : 1789 ∈ P := S1 1789 (by norm_num) (by norm_num) (hnz (by norm_num)) 64403 g64403 (by norm_num)
    have g118897 : 118897 ∈ P := S2 118897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118897 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 118897 g118897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1789 g1789 269 g269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2493) h  -- d = 2493: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 2493 = (2 ^ 200) ^ 12 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19 (by norm_num))
    have g4987 : 4987 ∈ P := S2 4987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4987 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4987 g4987 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2503) h  -- d = 2503: 23 | 1884481+1, 137+1
    rw [show (2:ℕ) ^ 2503 = (2 ^ 200) ^ 12 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33920657 : 33920657 ∈ P := S2 33920657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33920657 (by norm_num))
    have g1884481 : 1884481 ∈ P := S1 1884481 (by norm_num) (by norm_num) (hnz (by norm_num)) 33920657 g33920657 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1884481 g1884481 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2513) h  -- d = 2513: 11 | 43+1, 286483+1
    rw [show (2:ℕ) ^ 2513 = (2 ^ 200) ^ 12 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g286483 : 286483 ∈ P := S2 286483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 286483 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 286483 g286483 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2517) h  -- d = 2517: 5 | 3181489+1, 4079+1
    rw [show (2:ℕ) ^ 2517 = (2 ^ 200) ^ 12 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3181489 : 3181489 ∈ P := S2 3181489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3181489 (by norm_num))
    have g24473 : 24473 ∈ P := S1 24473 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 (by norm_num)
    have g4079 : 4079 ∈ P := S1 4079 (by norm_num) (by norm_num) (hnz (by norm_num)) 24473 g24473 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3181489 g3181489 4079 g4079 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2543) h  -- d = 2543: 5 | 1464769+1, 79+1
    rw [show (2:ℕ) ^ 2543 = (2 ^ 200) ^ 12 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1464769 : 1464769 ∈ P := S2 1464769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464769 (by norm_num))
    have g146477 : 146477 ∈ P := S1 146477 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 (by norm_num)
    have g24413 : 24413 ∈ P := S1 24413 (by norm_num) (by norm_num) (hnz (by norm_num)) 146477 g146477 (by norm_num)
    have g313 : 313 ∈ P := S1 313 (by norm_num) (by norm_num) (hnz (by norm_num)) 24413 g24413 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464769 g1464769 79 g79 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2549) h  -- d = 2549: 5^2 | 5099+1
    rw [show (2:ℕ) ^ 2549 = (2 ^ 200) ^ 12 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5099 : 5099 ∈ P := S2 5099 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5099 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5099 g5099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2559) h  -- d = 2559: 5^2 | 149+1
    rw [show (2:ℕ) ^ 2559 = (2 ^ 200) ^ 12 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6423091 : 6423091 ∈ P := S2 6423091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6423091 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 6423091 g6423091 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2571) h  -- d = 2571: 5^2 | 2749+1
    rw [show (2:ℕ) ^ 2571 = (2 ^ 200) ^ 12 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g714739 : 714739 ∈ P := S2 714739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 714739 (by norm_num))
    have g2749 : 2749 ∈ P := S1 2749 (by norm_num) (by norm_num) (hnz (by norm_num)) 714739 g714739 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2579) h  -- d = 2579: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 2579 = (2 ^ 200) ^ 12 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14891147 : 14891147 ∈ P := S2 14891147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14891147 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g797 : 797 ∈ P := S1 797 (by norm_num) (by norm_num) (hnz (by norm_num)) 14891147 g14891147 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 797 g797 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2589) h  -- d = 2589: 5 | 5179+1, 19+1
    rw [show (2:ℕ) ^ 2589 = (2 ^ 200) ^ 12 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5179 : 5179 ∈ P := S2 5179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5179 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5179 g5179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2605) h  -- d = 2605: 11 | 2^2605+1, 501203+1
    rw [show (2:ℕ) ^ 2605 = (2 ^ 200) ^ 13 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 5 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 501203 g501203 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2609) h  -- d = 2609: 7^2 | 20873+1
    rw [show (2:ℕ) ^ 2609 = (2 ^ 200) ^ 13 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20873 : 20873 ∈ P := S2 20873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20873 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20873 g20873 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2615) h  -- d = 2615: 11 | 2^2615+1, 36667531+1
    rw [show (2:ℕ) ^ 2615 = (2 ^ 200) ^ 13 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 15 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36667531 : 36667531 ∈ P := S2 36667531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36667531 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 36667531 g36667531 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2647) h  -- d = 2647: 5 | 8110409+1, 439+1
    rw [show (2:ℕ) ^ 2647 = (2 ^ 200) ^ 13 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8110409 : 8110409 ∈ P := S2 8110409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8110409 (by norm_num))
    have g3511 : 3511 ∈ P := S1 3511 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 3511 g3511 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8110409 g8110409 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2689) h  -- d = 2689: 7^2 | 523907+1
    rw [show (2:ℕ) ^ 2689 = (2 ^ 200) ^ 13 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6286883 : 6286883 ∈ P := S2 6286883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6286883 (by norm_num))
    have g523907 : 523907 ∈ P := S1 523907 (by norm_num) (by norm_num) (hnz (by norm_num)) 6286883 g6286883 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 523907 g523907 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2693) h  -- d = 2693: 5^2 | 449+1
    rw [show (2:ℕ) ^ 2693 = (2 ^ 200) ^ 13 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5387 : 5387 ∈ P := S2 5387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5387 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 5387 g5387 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2699) h  -- d = 2699: 5 | 1039+1, 19+1
    rw [show (2:ℕ) ^ 2699 = (2 ^ 200) ^ 13 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g469627 : 469627 ∈ P := S2 469627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 469627 (by norm_num))
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 469627 g469627 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1039 g1039 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2707) h  -- d = 2707: 19^2 | 7219+1
    rw [show (2:ℕ) ^ 2707 = (2 ^ 200) ^ 13 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43313 : 43313 ∈ P := S2 43313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43313 (by norm_num))
    have g7219 : 7219 ∈ P := S1 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) 43313 g43313 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 7219 g7219 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2711) h  -- d = 2711: 7^2 | 16267+1
    rw [show (2:ℕ) ^ 2711 = (2 ^ 200) ^ 13 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16267 : 16267 ∈ P := S2 16267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16267 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16267 g16267 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2719) h  -- d = 2719: 7^2 | 97+1
    rw [show (2:ℕ) ^ 2719 = (2 ^ 200) ^ 13 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174017 : 174017 ∈ P := S2 174017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174017 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 174017 g174017 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2733) h  -- d = 2733: 7 | 17496667+1, 41+1
    rw [show (2:ℕ) ^ 2733 = (2 ^ 200) ^ 13 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17496667 : 17496667 ∈ P := S2 17496667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17496667 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 17496667 g17496667 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17496667 g17496667 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2735) h  -- d = 2735: 11 | 2^2735+1, 16411+1
    rw [show (2:ℕ) ^ 2735 = (2 ^ 200) ^ 13 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 135 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16411 : 16411 ∈ P := S2 16411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16411 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 16411 g16411 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2741) h  -- d = 2741: 5 | 49339+1, 229+1
    rw [show (2:ℕ) ^ 2741 = (2 ^ 200) ^ 13 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49339 : 49339 ∈ P := S2 49339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49339 (by norm_num))
    have g5483 : 5483 ∈ P := S2 5483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5483 (by norm_num))
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 5483 g5483 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49339 g49339 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2753) h  -- d = 2753: 11 | 947033+1, 7660223+1
    rw [show (2:ℕ) ^ 2753 = (2 ^ 200) ^ 13 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g947033 : 947033 ∈ P := S2 947033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 947033 (by norm_num))
    have g30640891 : 30640891 ∈ P := S2 30640891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30640891 (by norm_num))
    have g7660223 : 7660223 ∈ P := S1 7660223 (by norm_num) (by norm_num) (hnz (by norm_num)) 30640891 g30640891 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 947033 g947033 7660223 g7660223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2817) h  -- d = 2817: 5 | 19+1, 180289+1
    rw [show (2:ℕ) ^ 2817 = (2 ^ 200) ^ 14 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19 (by norm_num))
    have g180289 : 180289 ∈ P := S2 180289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 180289 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 180289 g180289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2819) h  -- d = 2819: 5 | 2542739+1, 42379+1
    rw [show (2:ℕ) ^ 2819 = (2 ^ 200) ^ 14 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2542739 : 2542739 ∈ P := S2 2542739 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2542739 (by norm_num))
    have g42379 : 42379 ∈ P := S1 42379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2542739 g2542739 42379 g42379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2841) h  -- d = 2841: 7^2 | 5683+1
    rw [show (2:ℕ) ^ 2841 = (2 ^ 200) ^ 14 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5683 : 5683 ∈ P := S2 5683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5683 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5683 g5683 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2845) h  -- d = 2845: 11 | 2^2845+1, 197+1
    rw [show (2:ℕ) ^ 2845 = (2 ^ 200) ^ 14 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 45 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10243 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 197 g197 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2851) h  -- d = 2851: 7 | 17107+1, 13+1
    rw [show (2:ℕ) ^ 2851 = (2 ^ 200) ^ 14 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17107 : 17107 ∈ P := S2 17107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17107 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17107 g17107 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2855) h  -- d = 2855: 23 | 137+1, 152029+1
    rw [show (2:ℕ) ^ 2855 = (2 ^ 200) ^ 14 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g3648691 : 3648691 ∈ P := S2 3648691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3648691 (by norm_num))
    have g912173 : 912173 ∈ P := S1 912173 (by norm_num) (by norm_num) (hnz (by norm_num)) 3648691 g3648691 (by norm_num)
    have g152029 : 152029 ∈ P := S1 152029 (by norm_num) (by norm_num) (hnz (by norm_num)) 912173 g912173 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 152029 g152029 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2863) h  -- d = 2863: 11 | 43+1, 7535417+1
    rw [show (2:ℕ) ^ 2863 = (2 ^ 200) ^ 14 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g7535417 : 7535417 ∈ P := S2 7535417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7535417 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 7535417 g7535417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2903) h  -- d = 2903: 5 | 17419+1, 365779+1
    rw [show (2:ℕ) ^ 2903 = (2 ^ 200) ^ 14 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17419 : 17419 ∈ P := S2 17419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17419 (by norm_num))
    have g365779 : 365779 ∈ P := S2 365779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365779 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17419 g17419 365779 g365779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2939) h  -- d = 2939: 5^2 | 94049+1
    rw [show (2:ℕ) ^ 2939 = (2 ^ 200) ^ 14 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94049 : 94049 ∈ P := S2 94049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 94049 g94049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2947) h  -- d = 2947: 11 | 43+1, 4421+1
    rw [show (2:ℕ) ^ 2947 = (2 ^ 200) ^ 14 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g17683 : 17683 ∈ P := S2 17683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17683 (by norm_num))
    have g4421 : 4421 ∈ P := S1 4421 (by norm_num) (by norm_num) (hnz (by norm_num)) 17683 g17683 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 4421 g4421 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2949) h  -- d = 2949: 23 | 137+1, 229+1
    rw [show (2:ℕ) ^ 2949 = (2 ^ 200) ^ 14 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g1368337 : 1368337 ∈ P := S2 1368337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368337 (by norm_num))
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368337 g1368337 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2953) h  -- d = 2953: 5 | 59+1, 117119+1
    rw [show (2:ℕ) ^ 2953 = (2 ^ 200) ^ 14 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 153 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13820041 : 13820041 ∈ P := S2 13820041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13820041 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    have g117119 : 117119 ∈ P := S1 117119 (by norm_num) (by norm_num) (hnz (by norm_num)) 13820041 g13820041 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 117119 g117119 (by norm_num) (by norm_num)) (by norm_num)

theorem zat3_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743} : Finset ℕ) ∪
      ({751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929, 933, 937, 941, 967, 971, 977, 991, 993, 997, 1009} : Finset ℕ) ∪
      ({1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327} : Finset ℕ) ∪
      ({1329, 1345, 1355, 1361, 1367, 1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609} : Finset ℕ) ∪
      ({1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871, 1895, 1897, 1915, 1939, 1949} : Finset ℕ) ∪
      ({1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245} : Finset ℕ) ∪
      ({2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543} : Finset ℕ) ∪
      ({2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} : Finset ℕ) ∪
      ({2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact zat3_c0 hP h3P E d h
  · exact zat3_c1 hP h3P E d h
  · exact zat3_c2 hP h3P E d h
  · exact zat3_c3 hP h3P E d h
  · exact zat3_c4 hP h3P E d h
  · exact zat3_c5 hP h3P E d h
  · exact zat3_c6 hP h3P E d h
  · exact zat3_c7 hP h3P E d h
  · exact zat3_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 hf b4 b5 b6 b7 b8 b9 b10 _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have t1 := zat3_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929} ∪
      {933, 937, 941, 967, 971, 977, 991, 993, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1355, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871} ∪
      {1895, 1897, 1915, 1939, 1949, 1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245, 2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341} ∪
      {2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543, 2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} ∪
      {2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ),
      1 * k ∈ (({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743} : Finset ℕ) ∪
      ({751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929, 933, 937, 941, 967, 971, 977, 991, 993, 997, 1009} : Finset ℕ) ∪
      ({1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327} : Finset ℕ) ∪
      ({1329, 1345, 1355, 1361, 1367, 1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609} : Finset ℕ) ∪
      ({1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871, 1895, 1897, 1915, 1939, 1949} : Finset ℕ) ∪
      ({1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245} : Finset ℕ) ∪
      ({2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341, 2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543} : Finset ℕ) ∪
      ({2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} : Finset ℕ) ∪
      ({2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({263, 283, 293, 337, 367, 397, 433, 439, 461, 467, 479, 499, 541, 557, 587, 607, 631, 641, 647, 659, 661, 677, 683, 727, 743, 751, 787, 807, 809, 813, 821, 823, 843, 859, 881, 883, 887, 919, 921, 929} ∪
      {933, 937, 941, 967, 971, 977, 991, 993, 997, 1009, 1013, 1021, 1041, 1049, 1093, 1097, 1151, 1153, 1167, 1171, 1181, 1193, 1223, 1227, 1237, 1249, 1257, 1277, 1279, 1283, 1289, 1293, 1307, 1319, 1327, 1329, 1345, 1355, 1361, 1367} ∪
      {1399, 1427, 1439, 1451, 1461, 1481, 1487, 1493, 1499, 1509, 1527, 1531, 1535, 1555, 1565, 1567, 1569, 1571, 1579, 1609, 1613, 1621, 1627, 1655, 1667, 1707, 1721, 1731, 1733, 1735, 1745, 1765, 1779, 1789, 1795, 1803, 1823, 1839, 1857, 1871} ∪
      {1895, 1897, 1915, 1939, 1949, 1967, 1973, 2017, 2027, 2029, 2045, 2069, 2081, 2095, 2099, 2103, 2105, 2149, 2153, 2155, 2157, 2177, 2191, 2199, 2215, 2217, 2221, 2239, 2243, 2245, 2251, 2269, 2271, 2273, 2285, 2293, 2307, 2317, 2333, 2341} ∪
      {2347, 2357, 2383, 2391, 2399, 2435, 2441, 2447, 2471, 2477, 2493, 2503, 2513, 2517, 2543, 2549, 2559, 2571, 2579, 2589, 2605, 2609, 2615, 2647, 2689, 2693, 2699, 2707, 2711, 2719, 2733, 2735, 2741, 2753, 2817, 2819, 2841, 2845, 2851, 2855} ∪
      {2863, 2903, 2939, 2947, 2949, 2953} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 538 = 269
  · exact (h1 n h hiff he b2 hf hc hK b4 b5 b6 b7 b8 b9 b10).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 hf hc hK b4 b5 b6 b7 b8 b9 b10).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1_H3_R1
