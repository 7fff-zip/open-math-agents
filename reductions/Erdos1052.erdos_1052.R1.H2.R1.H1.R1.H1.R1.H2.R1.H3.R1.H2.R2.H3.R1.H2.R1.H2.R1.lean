import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n = 4 mod 8, a >= 292, and a satisfies the other conditions of the parent hypothesis)
-- by whether a = padicValNat 2 n is an odd multiple of 556 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   hd5e69c1_sieve: a is no odd multiple of any of 175 new values d = 4 mod 8, 412 <= d <= 11612,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (118), a prime dividing both 2^d+1 and some p+1 (14), a square dividing some p+1 (43).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 1112 = 556.   H2 (OPEN): a mod 1112 <> 556.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 31036), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (z12_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1112 = 556.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1112 = 556 →
    (∀ k ∈ ({103, 107, 109, 113, 127, 137, 151, 157, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277, 293, 313, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 479, 547, 571, 577, 587, 593, 599, 607, 613} ∪
      {617, 631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 797, 811, 821, 823, 829, 839, 853, 857, 877, 907, 911, 937, 947, 967, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171} ∪
      {1217, 1231, 1249, 1259, 1277, 1279, 1297, 1301, 1303, 1319, 1327, 1361, 1373, 1381, 1423, 1429, 1433, 1451, 1453, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1867, 1879, 1889, 1949} ∪
      {1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2089, 2099, 2113, 2131, 2143, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2609, 2633, 2647, 2671} ∪
      {2683, 2699, 2719, 2729, 2731, 2749, 2789, 2791, 2797, 2819, 2843, 2857, 2879, 2887, 2903} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 1048 ≠ 524 →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 4 →
      (q = 73 ∨ 101 ≤ q) ∧ q ∉ ({103, 107, 113, 127, 137, 151, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277} : Finset ℕ)) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    47 ∣ n →
    53 ∣ n →
    (71 ∣ n ∨ 107 ∣ n ∨ 127 ∣ n) →
    ¬ (71 ∣ n ∧ 107 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1112 <> 556.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1112 ≠ 556 →
    (∀ k ∈ ({103, 107, 109, 113, 127, 137, 151, 157, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277, 293, 313, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 479, 547, 571, 577, 587, 593, 599, 607, 613} ∪
      {617, 631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 797, 811, 821, 823, 829, 839, 853, 857, 877, 907, 911, 937, 947, 967, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171} ∪
      {1217, 1231, 1249, 1259, 1277, 1279, 1297, 1301, 1303, 1319, 1327, 1361, 1373, 1381, 1423, 1429, 1433, 1451, 1453, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1867, 1879, 1889, 1949} ∪
      {1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2089, 2099, 2113, 2131, 2143, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2609, 2633, 2647, 2671} ∪
      {2683, 2699, 2719, 2729, 2731, 2749, 2789, 2791, 2797, 2819, 2843, 2857, 2879, 2887, 2903} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 1048 ≠ 524 →
    padicValNat 2 n % 808 ≠ 404 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 4 →
      (q = 73 ∨ 101 ≤ q) ∧ q ∉ ({103, 107, 113, 127, 137, 151, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277} : Finset ℕ)) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    47 ∣ n →
    53 ∣ n →
    (71 ∣ n ∨ 107 ∣ n ∨ 127 ∣ n) →
    ¬ (71 ∣ n ∧ 107 ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem hd5e69c1_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({412, 428, 436, 452, 508, 548, 604, 628, 652, 716, 724, 788, 892, 908, 932, 1076, 1084, 1108, 1172, 1252, 1324, 1388, 1396, 1468, 1492} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 412) h  -- d = 412: 5^2 | 454849+1
    rw [show (2:ℕ) ^ 412 = (2 ^ 200) ^ 2 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g454849 : 454849 ∈ P := S2 454849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 454849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 454849 g454849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 428) h  -- d = 428: 5 | 4209809+1, 2168819+1
    rw [show (2:ℕ) ^ 428 = (2 ^ 200) ^ 2 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4209809 : 4209809 ∈ P := S2 4209809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4209809 (by norm_num))
    have g13012913 : 13012913 ∈ P := S2 13012913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13012913 (by norm_num))
    have g2168819 : 2168819 ∈ P := S1 2168819 (by norm_num) (by norm_num) (hnz (by norm_num)) 13012913 g13012913 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4209809 g4209809 2168819 g2168819 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 436) h  -- d = 436: 5^2 | 199+1
    rw [show (2:ℕ) ^ 436 = (2 ^ 200) ^ 2 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g598193 : 598193 ∈ P := S2 598193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 598193 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 598193 g598193 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 452) h  -- d = 452: 23 | 2851+1, 137+1
    rw [show (2:ℕ) ^ 452 = (2 ^ 200) ^ 2 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9041 : 9041 ∈ P := S2 9041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9041 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 9041 g9041 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 508) h  -- d = 508: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 508 = (2 ^ 200) ^ 2 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g3108961 : 3108961 ∈ P := S2 3108961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3108961 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3108961 g3108961 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 548) h  -- d = 548: 19^2 | 38226289+1
    rw [show (2:ℕ) ^ 548 = (2 ^ 200) ^ 2 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38226289 : 38226289 ∈ P := S2 38226289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38226289 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 38226289 g38226289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 604) h  -- d = 604: 31 | 2417+1, 2851+1
    rw [show (2:ℕ) ^ 604 = (2 ^ 200) ^ 3 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2417 : 2417 ∈ P := S2 2417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2417 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2417 g2417 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 628) h  -- d = 628: 5 | 3769+1, 389+1
    rw [show (2:ℕ) ^ 628 = (2 ^ 200) ^ 3 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7537 : 7537 ∈ P := S2 7537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7537 (by norm_num))
    have g3769 : 3769 ∈ P := S1 3769 (by norm_num) (by norm_num) (hnz (by norm_num)) 7537 g7537 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3769 g3769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 652) h  -- d = 652: 7^2 | 28322881+1
    rw [show (2:ℕ) ^ 652 = (2 ^ 200) ^ 3 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28322881 : 28322881 ∈ P := S2 28322881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28322881 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28322881 g28322881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 716) h  -- d = 716: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 716 = (2 ^ 200) ^ 3 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94513 : 94513 ∈ P := S2 94513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94513 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 94513 g94513 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 724) h  -- d = 724: 23 | 2897+1, 2851+1
    rw [show (2:ℕ) ^ 724 = (2 ^ 200) ^ 3 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2897 : 2897 ∈ P := S2 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2897 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2897 g2897 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 788) h  -- d = 788: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 788 = (2 ^ 200) ^ 3 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72497 : 72497 ∈ P := S2 72497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72497 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 72497 g72497 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 892) h  -- d = 892: 5 | 19+1, 3329+1
    rw [show (2:ℕ) ^ 892 = (2 ^ 200) ^ 4 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1391521 : 1391521 ∈ P := S2 1391521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1391521 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1391521 g1391521 (by norm_num)
    have g3329 : 3329 ∈ P := S1 3329 (by norm_num) (by norm_num) (hnz (by norm_num)) 1391521 g1391521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3329 g3329 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 908) h  -- d = 908: 17 | 2^908+1, 83537+1
    rw [show (2:ℕ) ^ 908 = (2 ^ 200) ^ 4 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g83537 : 83537 ∈ P := S2 83537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83537 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 83537 g83537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 932) h  -- d = 932: 17^2 | 74561+1
    rw [show (2:ℕ) ^ 932 = (2 ^ 200) ^ 4 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74561 : 74561 ∈ P := S2 74561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74561 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 74561 g74561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1076) h  -- d = 1076: 11 | 4037153+1, 131+1
    rw [show (2:ℕ) ^ 1076 = (2 ^ 200) ^ 5 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4037153 : 4037153 ∈ P := S2 4037153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4037153 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4037153 g4037153 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1084) h  -- d = 1084: 11^2 | 241+1
    rw [show (2:ℕ) ^ 1084 = (2 ^ 200) ^ 5 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4337 : 4337 ∈ P := S2 4337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4337 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 4337 g4337 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1108) h  -- d = 1108: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 1108 = (2 ^ 200) ^ 5 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13297 : 13297 ∈ P := S2 13297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13297 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 13297 g13297 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1172) h  -- d = 1172: 23^2 | 4231+1
    rw [show (2:ℕ) ^ 1172 = (2 ^ 200) ^ 5 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1345457 : 1345457 ∈ P := S2 1345457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1345457 (by norm_num))
    have g4231 : 4231 ∈ P := S1 4231 (by norm_num) (by norm_num) (hnz (by norm_num)) 1345457 g1345457 (by norm_num)
    exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4231 g4231 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1252) h  -- d = 1252: 5 | 5009+1, 389+1
    rw [show (2:ℕ) ^ 1252 = (2 ^ 200) ^ 6 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5009 : 5009 ∈ P := S2 5009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5009 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5009 g5009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1324) h  -- d = 1324: 31 | 1085681+1, 2851+1
    rw [show (2:ℕ) ^ 1324 = (2 ^ 200) ^ 6 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1085681 : 1085681 ∈ P := S2 1085681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1085681 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 1085681 g1085681 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1388) h  -- d = 1388: 7^2 | 8329+1
    rw [show (2:ℕ) ^ 1388 = (2 ^ 200) ^ 6 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16657 : 16657 ∈ P := S2 16657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16657 (by norm_num))
    have g8329 : 8329 ∈ P := S1 8329 (by norm_num) (by norm_num) (hnz (by norm_num)) 16657 g16657 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8329 g8329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1396) h  -- d = 1396: 5 | 150769+1, 389+1
    rw [show (2:ℕ) ^ 1396 = (2 ^ 200) ^ 6 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g150769 : 150769 ∈ P := S2 150769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150769 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 150769 g150769 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1468) h  -- d = 1468: 17 | 2^1468+1, 340577+1
    rw [show (2:ℕ) ^ 1468 = (2 ^ 200) ^ 7 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340577 : 340577 ∈ P := S2 340577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340577 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 340577 g340577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1492) h  -- d = 1492: 5 | 35809+1, 389+1
    rw [show (2:ℕ) ^ 1492 = (2 ^ 200) ^ 7 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35809 : 35809 ∈ P := S2 35809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35809 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35809 g35809 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({1604, 1636, 1756, 1796, 1844, 1868, 1916, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2452, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1604) h  -- d = 1604: 7^2 | 109073+1
    rw [show (2:ℕ) ^ 1604 = (2 ^ 200) ^ 8 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g109073 : 109073 ∈ P := S2 109073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109073 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109073 g109073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1636) h  -- d = 1636: 11 | 516977+1, 373+1
    rw [show (2:ℕ) ^ 1636 = (2 ^ 200) ^ 8 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g516977 : 516977 ∈ P := S2 516977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516977 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 516977 g516977 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 516977 g516977 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1756) h  -- d = 1756: 5^2 | 149+1
    rw [show (2:ℕ) ^ 1756 = (2 ^ 200) ^ 8 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g49169 : 49169 ∈ P := S2 49169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49169 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 49169 g49169 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1796) h  -- d = 1796: 5 | 14369+1, 2780209+1
    rw [show (2:ℕ) ^ 1796 = (2 ^ 200) ^ 8 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14369 : 14369 ∈ P := S2 14369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14369 (by norm_num))
    have g2780209 : 2780209 ∈ P := S2 2780209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2780209 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14369 g14369 2780209 g2780209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1844) h  -- d = 1844: 5 | 22129+1, 389+1
    rw [show (2:ℕ) ^ 1844 = (2 ^ 200) ^ 9 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22129 : 22129 ∈ P := S2 22129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22129 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22129 g22129 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1868) h  -- d = 1868: 11 | 597761+1, 131+1
    rw [show (2:ℕ) ^ 1868 = (2 ^ 200) ^ 9 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g597761 : 597761 ∈ P := S2 597761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 597761 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 597761 g597761 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 1916) h  -- d = 1916: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 1916 = (2 ^ 200) ^ 9 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g459841 : 459841 ∈ P := S2 459841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 459841 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 459841 g459841 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2188) h  -- d = 2188: 5 | 1459+1, 389+1
    rw [show (2:ℕ) ^ 2188 = (2 ^ 200) ^ 10 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8753 : 8753 ∈ P := S2 8753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8753 (by norm_num))
    have g1459 : 1459 ∈ P := S1 1459 (by norm_num) (by norm_num) (hnz (by norm_num)) 8753 g8753 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1459 g1459 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2284) h  -- d = 2284: 5 | 30678689+1, 139+1
    rw [show (2:ℕ) ^ 2284 = (2 ^ 200) ^ 11 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30678689 : 30678689 ∈ P := S2 30678689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30678689 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 30678689 g30678689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30678689 g30678689 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2308) h  -- d = 2308: 11 | 27697+1, 131+1
    rw [show (2:ℕ) ^ 2308 = (2 ^ 200) ^ 11 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27697 : 27697 ∈ P := S2 27697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27697 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27697 g27697 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2348) h  -- d = 2348: 5 | 1493329+1, 389+1
    rw [show (2:ℕ) ^ 2348 = (2 ^ 200) ^ 11 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2986657 : 2986657 ∈ P := S2 2986657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2986657 (by norm_num))
    have g1493329 : 1493329 ∈ P := S1 1493329 (by norm_num) (by norm_num) (hnz (by norm_num)) 2986657 g2986657 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1493329 g1493329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2372) h  -- d = 2372: 7 | 370033+1, 26431+1
    rw [show (2:ℕ) ^ 2372 = (2 ^ 200) ^ 11 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370033 : 370033 ∈ P := S2 370033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370033 (by norm_num))
    have g26431 : 26431 ∈ P := S1 26431 (by norm_num) (by norm_num) (hnz (by norm_num)) 370033 g370033 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 370033 g370033 26431 g26431 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2396) h  -- d = 2396: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 2396 = (2 ^ 200) ^ 11 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1178833 : 1178833 ∈ P := S2 1178833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1178833 (by norm_num))
    have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 1178833 g1178833 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 911 g911 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2428) h  -- d = 2428: 5 | 475889+1, 29+1
    rw [show (2:ℕ) ^ 2428 = (2 ^ 200) ^ 12 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g475889 : 475889 ∈ P := S2 475889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 475889 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 475889 g475889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 475889 g475889 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2452) h  -- d = 2452: 13 | 294241+1, 389+1
    rw [show (2:ℕ) ^ 2452 = (2 ^ 200) ^ 12 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g294241 : 294241 ∈ P := S2 294241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294241 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 294241 g294241 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2468) h  -- d = 2468: 5^2 | 124699+1
    rw [show (2:ℕ) ^ 2468 = (2 ^ 200) ^ 12 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4738561 : 4738561 ∈ P := S2 4738561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4738561 (by norm_num))
    have g124699 : 124699 ∈ P := S1 124699 (by norm_num) (by norm_num) (hnz (by norm_num)) 4738561 g4738561 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 124699 g124699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2524) h  -- d = 2524: 17 | 2^2524+1, 4644161+1
    rw [show (2:ℕ) ^ 2524 = (2 ^ 200) ^ 12 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4644161 : 4644161 ∈ P := S2 4644161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4644161 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4644161 g4644161 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2564) h  -- d = 2564: 97 | 153841+1, 3138337+1
    rw [show (2:ℕ) ^ 2564 = (2 ^ 200) ^ 12 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g153841 : 153841 ∈ P := S2 153841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153841 (by norm_num))
    have g3138337 : 3138337 ∈ P := S2 3138337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3138337 (by norm_num))
    exact absurd (S3 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 153841 g153841 3138337 g3138337 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2572) h  -- d = 2572: 7^2 | 10289+1
    rw [show (2:ℕ) ^ 2572 = (2 ^ 200) ^ 12 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10289 : 10289 ∈ P := S2 10289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10289 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10289 g10289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2612) h  -- d = 2612: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 2612 = (2 ^ 200) ^ 13 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20897 : 20897 ∈ P := S2 20897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20897 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 20897 g20897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2636) h  -- d = 2636: 23 | 6885233+1, 2851+1
    rw [show (2:ℕ) ^ 2636 = (2 ^ 200) ^ 13 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6885233 : 6885233 ∈ P := S2 6885233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6885233 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6885233 g6885233 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2644) h  -- d = 2644: 5 | 389+1, 829+1
    rw [show (2:ℕ) ^ 2644 = (2 ^ 200) ^ 13 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1396033 : 1396033 ∈ P := S2 1396033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1396033 (by norm_num))
    have g698017 : 698017 ∈ P := S1 698017 (by norm_num) (by norm_num) (hnz (by norm_num)) 1396033 g1396033 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 698017 g698017 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2692) h  -- d = 2692: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 2692 = (2 ^ 200) ^ 13 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g236897 : 236897 ∈ P := S2 236897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 236897 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 236897 g236897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2764) h  -- d = 2764: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 2764 = (2 ^ 200) ^ 13 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g243233 : 243233 ∈ P := S2 243233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 243233 (by norm_num))
    have g13513 : 13513 ∈ P := S1 13513 (by norm_num) (by norm_num) (hnz (by norm_num)) 243233 g243233 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 13513 g13513 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2908) h  -- d = 2908: 5 | 1093409+1, 21914689+1
    rw [show (2:ℕ) ^ 2908 = (2 ^ 200) ^ 14 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1093409 : 1093409 ∈ P := S2 1093409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1093409 (by norm_num))
    have g21914689 : 21914689 ∈ P := S2 21914689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21914689 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093409 g1093409 21914689 g21914689 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({2932, 2972, 3028, 3076, 3092, 3188, 3244, 3284, 3292, 3316, 3356, 3412, 3428, 3508, 3628, 3644, 3748, 3788, 3868, 4084, 4132, 4204, 4348, 4364, 4372} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2932) h  -- d = 2932: 5 | 389+1, 59+1
    rw [show (2:ℕ) ^ 2932 = (2 ^ 200) ^ 14 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g785777 : 785777 ∈ P := S2 785777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 785777 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 785777 g785777 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 2972) h  -- d = 2972: 5 | 71329+1, 1019+1
    rw [show (2:ℕ) ^ 2972 = (2 ^ 200) ^ 14 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g71329 : 71329 ∈ P := S2 71329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71329 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 71329 g71329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 71329 g71329 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3028) h  -- d = 3028: 13^2 | 337+1
    rw [show (2:ℕ) ^ 3028 = (2 ^ 200) ^ 15 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12113 : 12113 ∈ P := S2 12113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12113 (by norm_num))
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 12113 g12113 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3076) h  -- d = 3076: 5 | 270689+1, 1289+1
    rw [show (2:ℕ) ^ 3076 = (2 ^ 200) ^ 15 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g270689 : 270689 ∈ P := S2 270689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 270689 (by norm_num))
    have g1289 : 1289 ∈ P := S1 1289 (by norm_num) (by norm_num) (hnz (by norm_num)) 270689 g270689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 270689 g270689 1289 g1289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3092) h  -- d = 3092: 5 | 1620209+1, 1019+1
    rw [show (2:ℕ) ^ 3092 = (2 ^ 200) ^ 15 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1620209 : 1620209 ∈ P := S2 1620209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1620209 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 1620209 g1620209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1620209 g1620209 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3188) h  -- d = 3188: 5 | 55259+1, 389+1
    rw [show (2:ℕ) ^ 3188 = (2 ^ 200) ^ 15 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g331553 : 331553 ∈ P := S2 331553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 331553 (by norm_num))
    have g55259 : 55259 ∈ P := S1 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) 331553 g331553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3244) h  -- d = 3244: 5 | 15139+1, 389+1
    rw [show (2:ℕ) ^ 3244 = (2 ^ 200) ^ 16 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90833 : 90833 ∈ P := S2 90833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90833 (by norm_num))
    have g15139 : 15139 ∈ P := S1 15139 (by norm_num) (by norm_num) (hnz (by norm_num)) 90833 g90833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15139 g15139 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3284) h  -- d = 3284: 5^2 | 236449+1
    rw [show (2:ℕ) ^ 3284 = (2 ^ 200) ^ 16 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g236449 : 236449 ∈ P := S2 236449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 236449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 236449 g236449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3292) h  -- d = 3292: 5 | 8779+1, 389+1
    rw [show (2:ℕ) ^ 3292 = (2 ^ 200) ^ 16 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52673 : 52673 ∈ P := S2 52673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52673 (by norm_num))
    have g8779 : 8779 ∈ P := S1 8779 (by norm_num) (by norm_num) (hnz (by norm_num)) 52673 g52673 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8779 g8779 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3316) h  -- d = 3316: 11 | 1691161+1, 131+1
    rw [show (2:ℕ) ^ 3316 = (2 ^ 200) ^ 16 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3382321 : 3382321 ∈ P := S2 3382321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3382321 (by norm_num))
    have g1691161 : 1691161 ∈ P := S1 1691161 (by norm_num) (by norm_num) (hnz (by norm_num)) 3382321 g3382321 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1691161 g1691161 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3356) h  -- d = 3356: 31 | 2886161+1, 2851+1
    rw [show (2:ℕ) ^ 3356 = (2 ^ 200) ^ 16 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2886161 : 2886161 ∈ P := S2 2886161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2886161 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2886161 g2886161 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3412) h  -- d = 3412: 5^2 | 13649+1
    rw [show (2:ℕ) ^ 3412 = (2 ^ 200) ^ 17 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13649 : 13649 ∈ P := S2 13649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13649 g13649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3428) h  -- d = 3428: 5^2 | 4511249+1
    rw [show (2:ℕ) ^ 3428 = (2 ^ 200) ^ 17 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4511249 : 4511249 ∈ P := S2 4511249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4511249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4511249 g4511249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3508) h  -- d = 3508: 5 | 2339+1, 389+1
    rw [show (2:ℕ) ^ 3508 = (2 ^ 200) ^ 17 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14033 : 14033 ∈ P := S2 14033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14033 (by norm_num))
    have g2339 : 2339 ∈ P := S1 2339 (by norm_num) (by norm_num) (hnz (by norm_num)) 14033 g14033 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2339 g2339 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3628) h  -- d = 3628: 31 | 667553+1, 2851+1
    rw [show (2:ℕ) ^ 3628 = (2 ^ 200) ^ 18 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g667553 : 667553 ∈ P := S2 667553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 667553 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 667553 g667553 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3644) h  -- d = 3644: 5^2 | 335249+1
    rw [show (2:ℕ) ^ 3644 = (2 ^ 200) ^ 18 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g335249 : 335249 ∈ P := S2 335249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 335249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 335249 g335249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3748) h  -- d = 3748: 5^2 | 5532049+1
    rw [show (2:ℕ) ^ 3748 = (2 ^ 200) ^ 18 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5532049 : 5532049 ∈ P := S2 5532049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5532049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5532049 g5532049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3788) h  -- d = 3788: 31 | 2851+1, 272737+1
    rw [show (2:ℕ) ^ 3788 = (2 ^ 200) ^ 18 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g545473 : 545473 ∈ P := S2 545473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 545473 (by norm_num))
    have g272737 : 272737 ∈ P := S1 272737 (by norm_num) (by norm_num) (hnz (by norm_num)) 545473 g545473 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 272737 g272737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3868) h  -- d = 3868: 5 | 2579+1, 389+1
    rw [show (2:ℕ) ^ 3868 = (2 ^ 200) ^ 19 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15473 : 15473 ∈ P := S2 15473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15473 (by norm_num))
    have g2579 : 2579 ∈ P := S1 2579 (by norm_num) (by norm_num) (hnz (by norm_num)) 15473 g15473 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2579 g2579 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4084) h  -- d = 4084: 5 | 389+1, 1289+1
    rw [show (2:ℕ) ^ 4084 = (2 ^ 200) ^ 20 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4851793 : 4851793 ∈ P := S2 4851793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4851793 (by norm_num))
    have g2425897 : 2425897 ∈ P := S1 2425897 (by norm_num) (by norm_num) (hnz (by norm_num)) 4851793 g4851793 (by norm_num)
    have g1289 : 1289 ∈ P := S1 1289 (by norm_num) (by norm_num) (hnz (by norm_num)) 2425897 g2425897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1289 g1289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4132) h  -- d = 4132: 5 | 16529+1, 19+1
    rw [show (2:ℕ) ^ 4132 = (2 ^ 200) ^ 20 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16529 : 16529 ∈ P := S2 16529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16529 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 16529 g16529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16529 g16529 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4204) h  -- d = 4204: 31 | 2851+1, 557+1
    rw [show (2:ℕ) ^ 4204 = (2 ^ 200) ^ 21 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g353137 : 353137 ∈ P := S2 353137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 353137 (by norm_num))
    have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 353137 g353137 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 557 g557 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4348) h  -- d = 4348: 7 | 13+1, 223+1
    rw [show (2:ℕ) ^ 4348 = (2 ^ 200) ^ 21 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17393 : 17393 ∈ P := S2 17393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17393 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17393 g17393 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 17393 g17393 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4364) h  -- d = 4364: 5 | 23967089+1, 1409+1
    rw [show (2:ℕ) ^ 4364 = (2 ^ 200) ^ 21 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23967089 : 23967089 ∈ P := S2 23967089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23967089 (by norm_num))
    have g1409 : 1409 ∈ P := S1 1409 (by norm_num) (by norm_num) (hnz (by norm_num)) 23967089 g23967089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23967089 g23967089 1409 g1409 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4372) h  -- d = 4372: 11 | 17489+1, 131+1
    rw [show (2:ℕ) ^ 4372 = (2 ^ 200) ^ 21 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17489 : 17489 ∈ P := S2 17489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17489 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17489 g17489 131 g131 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4412, 4436, 4492, 4516, 4684, 4868, 4924, 4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5444, 5492, 5524, 5692, 5716, 5732, 5804, 5812, 5836} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4412) h  -- d = 4412: 5 | 41179+1, 389+1
    rw [show (2:ℕ) ^ 4412 = (2 ^ 200) ^ 22 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g247073 : 247073 ∈ P := S2 247073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 247073 (by norm_num))
    have g41179 : 41179 ∈ P := S1 41179 (by norm_num) (by norm_num) (hnz (by norm_num)) 247073 g247073 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 41179 g41179 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4436) h  -- d = 4436: 31 | 2851+1, 619+1
    rw [show (2:ℕ) ^ 4436 = (2 ^ 200) ^ 22 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g53233 : 53233 ∈ P := S2 53233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53233 (by norm_num))
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 53233 g53233 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4492) h  -- d = 4492: 13 | 215617+1, 8293+1
    rw [show (2:ℕ) ^ 4492 = (2 ^ 200) ^ 22 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g215617 : 215617 ∈ P := S2 215617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215617 (by norm_num))
    have g8293 : 8293 ∈ P := S1 8293 (by norm_num) (by norm_num) (hnz (by norm_num)) 215617 g215617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 215617 g215617 8293 g8293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4516) h  -- d = 4516: 7 | 1571569+1, 13+1
    rw [show (2:ℕ) ^ 4516 = (2 ^ 200) ^ 22 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1571569 : 1571569 ∈ P := S2 1571569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1571569 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1571569 g1571569 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1571569 g1571569 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4684) h  -- d = 4684: 11 | 56209+1, 131+1
    rw [show (2:ℕ) ^ 4684 = (2 ^ 200) ^ 23 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56209 : 56209 ∈ P := S2 56209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56209 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 56209 g56209 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4868) h  -- d = 4868: 13^2 | 2044561+1
    rw [show (2:ℕ) ^ 4868 = (2 ^ 200) ^ 24 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2044561 : 2044561 ∈ P := S2 2044561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2044561 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2044561 g2044561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4924) h  -- d = 4924: 7^2 | 19697+1
    rw [show (2:ℕ) ^ 4924 = (2 ^ 200) ^ 24 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19697 : 19697 ∈ P := S2 19697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19697 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 19697 g19697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4996) h  -- d = 4996: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 4996 = (2 ^ 200) ^ 24 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1099121 : 1099121 ∈ P := S2 1099121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1099121 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1099121 g1099121 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5036) h  -- d = 5036: 17 | 2^5036+1, 40289+1
    rw [show (2:ℕ) ^ 5036 = (2 ^ 200) ^ 25 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40289 : 40289 ∈ P := S2 40289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40289 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 40289 g40289 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5108) h  -- d = 5108: 7 | 4903681+1, 41+1
    rw [show (2:ℕ) ^ 5108 = (2 ^ 200) ^ 25 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4903681 : 4903681 ∈ P := S2 4903681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4903681 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 4903681 g4903681 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4903681 g4903681 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5116) h  -- d = 5116: 5 | 809+1, 389+1
    rw [show (2:ℕ) ^ 5116 = (2 ^ 200) ^ 25 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1800833 : 1800833 ∈ P := S2 1800833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1800833 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 1800833 g1800833 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5188) h  -- d = 5188: 17^2 | 577+1
    rw [show (2:ℕ) ^ 5188 = (2 ^ 200) ^ 25 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20753 : 20753 ∈ P := S2 20753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20753 (by norm_num))
    have g1153 : 1153 ∈ P := S1 1153 (by norm_num) (by norm_num) (hnz (by norm_num)) 20753 g20753 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153 g1153 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5204) h  -- d = 5204: 11 | 197+1, 131+1
    rw [show (2:ℕ) ^ 5204 = (2 ^ 200) ^ 26 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g124897 : 124897 ∈ P := S2 124897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124897 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 124897 g124897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5212) h  -- d = 5212: 5^2 | 20849+1
    rw [show (2:ℕ) ^ 5212 = (2 ^ 200) ^ 26 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20849 : 20849 ∈ P := S2 20849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20849 g20849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5276) h  -- d = 5276: 17 | 2^5276+1, 67+1
    rw [show (2:ℕ) ^ 5276 = (2 ^ 200) ^ 26 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42209 : 42209 ∈ P := S2 42209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42209 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 42209 g42209 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5308) h  -- d = 5308: 5 | 3588209+1, 39869+1
    rw [show (2:ℕ) ^ 5308 = (2 ^ 200) ^ 26 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3588209 : 3588209 ∈ P := S2 3588209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3588209 (by norm_num))
    have g39869 : 39869 ∈ P := S1 39869 (by norm_num) (by norm_num) (hnz (by norm_num)) 3588209 g3588209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3588209 g3588209 39869 g39869 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5444) h  -- d = 5444: 23 | 108881+1, 2851+1
    rw [show (2:ℕ) ^ 5444 = (2 ^ 200) ^ 27 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108881 : 108881 ∈ P := S2 108881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108881 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 108881 g108881 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5492) h  -- d = 5492: 11 | 14696593+1, 197+1
    rw [show (2:ℕ) ^ 5492 = (2 ^ 200) ^ 27 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14696593 : 14696593 ∈ P := S2 14696593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14696593 (by norm_num))
    have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 14696593 g14696593 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14696593 g14696593 197 g197 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5524) h  -- d = 5524: 11^2 | 15246241+1
    rw [show (2:ℕ) ^ 5524 = (2 ^ 200) ^ 27 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15246241 : 15246241 ∈ P := S2 15246241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15246241 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15246241 g15246241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5692) h  -- d = 5692: 23 | 22769+1, 2851+1
    rw [show (2:ℕ) ^ 5692 = (2 ^ 200) ^ 28 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22769 : 22769 ∈ P := S2 22769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22769 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 22769 g22769 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5716) h  -- d = 5716: 11^2 | 5081+1
    rw [show (2:ℕ) ^ 5716 = (2 ^ 200) ^ 28 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g91457 : 91457 ∈ P := S2 91457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91457 (by norm_num))
    have g5081 : 5081 ∈ P := S1 5081 (by norm_num) (by norm_num) (hnz (by norm_num)) 91457 g91457 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5081 g5081 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5732) h  -- d = 5732: 5 | 252209+1, 389+1
    rw [show (2:ℕ) ^ 5732 = (2 ^ 200) ^ 28 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g252209 : 252209 ∈ P := S2 252209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 252209 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 252209 g252209 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5804) h  -- d = 5804: 17^2 | 139297+1
    rw [show (2:ℕ) ^ 5804 = (2 ^ 200) ^ 29 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139297 : 139297 ∈ P := S2 139297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139297 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 139297 g139297 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5812) h  -- d = 5812: 11 | 92993+1, 131+1
    rw [show (2:ℕ) ^ 5812 = (2 ^ 200) ^ 29 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g92993 : 92993 ∈ P := S2 92993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92993 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 92993 g92993 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5836) h  -- d = 5836: 7 | 2334401+1, 210097+1
    rw [show (2:ℕ) ^ 5836 = (2 ^ 200) ^ 29 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2334401 : 2334401 ∈ P := S2 2334401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2334401 (by norm_num))
    have g420193 : 420193 ∈ P := S2 420193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 420193 (by norm_num))
    have g210097 : 210097 ∈ P := S1 210097 (by norm_num) (by norm_num) (hnz (by norm_num)) 420193 g420193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2334401 g2334401 210097 g210097 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676, 6884, 6932, 7108, 7132, 7324, 7444, 7468, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5932) h  -- d = 5932: 23 | 142369+1, 2851+1
    rw [show (2:ℕ) ^ 5932 = (2 ^ 200) ^ 29 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g142369 : 142369 ∈ P := S2 142369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142369 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 142369 g142369 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5948) h  -- d = 5948: 7^2 | 214129+1
    rw [show (2:ℕ) ^ 5948 = (2 ^ 200) ^ 29 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214129 : 214129 ∈ P := S2 214129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214129 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 214129 g214129 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5996) h  -- d = 5996: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5996 = (2 ^ 200) ^ 29 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1487009 : 1487009 ∈ P := S2 1487009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1487009 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 1487009 g1487009 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6124) h  -- d = 6124: 7^2 | 612401+1
    rw [show (2:ℕ) ^ 6124 = (2 ^ 200) ^ 30 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g612401 : 612401 ∈ P := S2 612401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 612401 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 612401 g612401 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6268) h  -- d = 6268: 5^2 | 199+1
    rw [show (2:ℕ) ^ 6268 = (2 ^ 200) ^ 31 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25073 : 25073 ∈ P := S2 25073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25073 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 25073 g25073 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6388) h  -- d = 6388: 13 | 233+1, 389+1
    rw [show (2:ℕ) ^ 6388 = (2 ^ 200) ^ 31 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g153313 : 153313 ∈ P := S2 153313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153313 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 153313 g153313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6404) h  -- d = 6404: 5 | 370009+1, 389+1
    rw [show (2:ℕ) ^ 6404 = (2 ^ 200) ^ 32 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6660161 : 6660161 ∈ P := S2 6660161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6660161 (by norm_num))
    have g370009 : 370009 ∈ P := S1 370009 (by norm_num) (by norm_num) (hnz (by norm_num)) 6660161 g6660161 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 370009 g370009 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6428) h  -- d = 6428: 5 | 38569+1, 389+1
    rw [show (2:ℕ) ^ 6428 = (2 ^ 200) ^ 32 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g77137 : 77137 ∈ P := S2 77137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77137 (by norm_num))
    have g38569 : 38569 ∈ P := S1 38569 (by norm_num) (by norm_num) (hnz (by norm_num)) 77137 g77137 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 38569 g38569 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6652) h  -- d = 6652: 17 | 2^6652+1, 67+1
    rw [show (2:ℕ) ^ 6652 = (2 ^ 200) ^ 33 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38421953 : 38421953 ∈ P := S2 38421953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38421953 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 38421953 g38421953 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6676) h  -- d = 6676: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 6676 = (2 ^ 200) ^ 33 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33246481 : 33246481 ∈ P := S2 33246481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33246481 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 33246481 g33246481 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6884) h  -- d = 6884: 5^2 | 349+1
    rw [show (2:ℕ) ^ 6884 = (2 ^ 200) ^ 34 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g550721 : 550721 ∈ P := S2 550721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 550721 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 550721 g550721 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6932) h  -- d = 6932: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 6932 = (2 ^ 200) ^ 34 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1996417 : 1996417 ∈ P := S2 1996417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1996417 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1996417 g1996417 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7108) h  -- d = 7108: 5^2 | 42649+1
    rw [show (2:ℕ) ^ 7108 = (2 ^ 200) ^ 35 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g85297 : 85297 ∈ P := S2 85297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 85297 (by norm_num))
    have g42649 : 42649 ∈ P := S1 42649 (by norm_num) (by norm_num) (hnz (by norm_num)) 85297 g85297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42649 g42649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7132) h  -- d = 7132: 17 | 2^7132+1, 67+1
    rw [show (2:ℕ) ^ 7132 = (2 ^ 200) ^ 35 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g199697 : 199697 ∈ P := S2 199697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199697 (by norm_num))
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 199697 g199697 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 401 g401 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7324) h  -- d = 7324: 389 | 101917+1, 19730857+1
    rw [show (2:ℕ) ^ 7324 = (2 ^ 200) ^ 36 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g39461713 : 39461713 ∈ P := S2 39461713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39461713 (by norm_num))
    have g19730857 : 19730857 ∈ P := S1 19730857 (by norm_num) (by norm_num) (hnz (by norm_num)) 39461713 g39461713 (by norm_num)
    exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 19730857 g19730857 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7444) h  -- d = 7444: 5^2 | 1429249+1
    rw [show (2:ℕ) ^ 7444 = (2 ^ 200) ^ 37 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1429249 : 1429249 ∈ P := S2 1429249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1429249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1429249 g1429249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7468) h  -- d = 7468: 13 | 29873+1, 389+1
    rw [show (2:ℕ) ^ 7468 = (2 ^ 200) ^ 37 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29873 : 29873 ∈ P := S2 29873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29873 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 29873 g29873 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7516) h  -- d = 7516: 7^2 | 270577+1
    rw [show (2:ℕ) ^ 7516 = (2 ^ 200) ^ 37 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g270577 : 270577 ∈ P := S2 270577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 270577 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 270577 g270577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7556) h  -- d = 7556: 5^2 | 60449+1
    rw [show (2:ℕ) ^ 7556 = (2 ^ 200) ^ 37 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g60449 : 60449 ∈ P := S2 60449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 60449 g60449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7796) h  -- d = 7796: 17 | 2^7796+1, 21589+1
    rw [show (2:ℕ) ^ 7796 = (2 ^ 200) ^ 38 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g561313 : 561313 ∈ P := S2 561313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 561313 (by norm_num))
    have g21589 : 21589 ∈ P := S1 21589 (by norm_num) (by norm_num) (hnz (by norm_num)) 561313 g561313 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 21589 g21589 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7804) h  -- d = 7804: 5 | 19+1, 109+1
    rw [show (2:ℕ) ^ 7804 = (2 ^ 200) ^ 39 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5993473 : 5993473 ∈ P := S2 5993473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5993473 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 5993473 g5993473 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 5993473 g5993473 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7892) h  -- d = 7892: 23 | 8586497+1, 2851+1
    rw [show (2:ℕ) ^ 7892 = (2 ^ 200) ^ 39 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8586497 : 8586497 ∈ P := S2 8586497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8586497 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 8586497 g8586497 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7916) h  -- d = 7916: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 7916 = (2 ^ 200) ^ 39 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11177393 : 11177393 ∈ P := S2 11177393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11177393 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 11177393 g11177393 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7948) h  -- d = 7948: 5 | 389+1, 379+1
    rw [show (2:ℕ) ^ 7948 = (2 ^ 200) ^ 39 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g31793 : 31793 ∈ P := S2 31793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31793 (by norm_num))
    have g757 : 757 ∈ P := S1 757 (by norm_num) (by norm_num) (hnz (by norm_num)) 31793 g31793 (by norm_num)
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 757 g757 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 379 g379 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7988) h  -- d = 7988: 5 | 18180689+1, 1489+1
    rw [show (2:ℕ) ^ 7988 = (2 ^ 200) ^ 39 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18180689 : 18180689 ∈ P := S2 18180689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18180689 (by norm_num))
    have g1489 : 1489 ∈ P := S1 1489 (by norm_num) (by norm_num) (hnz (by norm_num)) 18180689 g18180689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18180689 g18180689 1489 g1489 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7996, 8212, 8276, 8324, 8332, 8356, 8396, 8452, 8524, 8572, 8612, 8644, 8812, 8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 7996) h  -- d = 7996: 5 | 389+1, 239+1
    rw [show (2:ℕ) ^ 7996 = (2 ^ 200) ^ 39 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g41867057 : 41867057 ∈ P := S2 41867057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41867057 (by norm_num))
    have g6977843 : 6977843 ∈ P := S1 6977843 (by norm_num) (by norm_num) (hnz (by norm_num)) 41867057 g41867057 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 6977843 g6977843 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8212) h  -- d = 8212: 5 | 197089+1, 19709+1
    rw [show (2:ℕ) ^ 8212 = (2 ^ 200) ^ 41 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197089 : 197089 ∈ P := S2 197089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197089 (by norm_num))
    have g19709 : 19709 ∈ P := S1 19709 (by norm_num) (by norm_num) (hnz (by norm_num)) 197089 g197089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 197089 g197089 19709 g19709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8276) h  -- d = 8276: 5 | 8507729+1, 29+1
    rw [show (2:ℕ) ^ 8276 = (2 ^ 200) ^ 41 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8507729 : 8507729 ∈ P := S2 8507729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8507729 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 8507729 g8507729 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8507729 g8507729 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8324) h  -- d = 8324: 11 | 66593+1, 131+1
    rw [show (2:ℕ) ^ 8324 = (2 ^ 200) ^ 41 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g66593 : 66593 ∈ P := S2 66593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66593 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 66593 g66593 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8332) h  -- d = 8332: 17 | 2^8332+1, 101+1
    rw [show (2:ℕ) ^ 8332 = (2 ^ 200) ^ 41 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33329 : 33329 ∈ P := S2 33329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33329 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 33329 g33329 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8356) h  -- d = 8356: 5 | 389+1, 619+1
    rw [show (2:ℕ) ^ 8356 = (2 ^ 200) ^ 41 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g133697 : 133697 ∈ P := S2 133697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133697 (by norm_num))
    have g22283 : 22283 ∈ P := S1 22283 (by norm_num) (by norm_num) (hnz (by norm_num)) 133697 g133697 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 22283 g22283 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8396) h  -- d = 8396: 5 | 2585969+1, 59+1
    rw [show (2:ℕ) ^ 8396 = (2 ^ 200) ^ 41 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2585969 : 2585969 ∈ P := S2 2585969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2585969 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2585969 g2585969 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2585969 g2585969 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8452) h  -- d = 8452: 7^2 | 33809+1
    rw [show (2:ℕ) ^ 8452 = (2 ^ 200) ^ 42 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33809 : 33809 ∈ P := S2 33809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33809 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 33809 g33809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8524) h  -- d = 8524: 13^2 | 3041+1
    rw [show (2:ℕ) ^ 8524 = (2 ^ 200) ^ 42 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1125169 : 1125169 ∈ P := S2 1125169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1125169 (by norm_num))
    have g3041 : 3041 ∈ P := S1 3041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1125169 g1125169 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3041 g3041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8572) h  -- d = 8572: 5 | 22859+1, 389+1
    rw [show (2:ℕ) ^ 8572 = (2 ^ 200) ^ 42 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g137153 : 137153 ∈ P := S2 137153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137153 (by norm_num))
    have g22859 : 22859 ∈ P := S1 22859 (by norm_num) (by norm_num) (hnz (by norm_num)) 137153 g137153 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22859 g22859 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8612) h  -- d = 8612: 11 | 11483+1, 131+1
    rw [show (2:ℕ) ^ 8612 = (2 ^ 200) ^ 43 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g68897 : 68897 ∈ P := S2 68897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68897 (by norm_num))
    have g11483 : 11483 ∈ P := S1 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) 68897 g68897 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8644) h  -- d = 8644: 23 | 2851+1, 2207+1
    rw [show (2:ℕ) ^ 8644 = (2 ^ 200) ^ 43 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g207457 : 207457 ∈ P := S2 207457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207457 (by norm_num))
    have g2207 : 2207 ∈ P := S1 2207 (by norm_num) (by norm_num) (hnz (by norm_num)) 207457 g207457 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 2207 g2207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8812) h  -- d = 8812: 5 | 4519+1, 389+1
    rw [show (2:ℕ) ^ 8812 = (2 ^ 200) ^ 44 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g352481 : 352481 ∈ P := S2 352481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 352481 (by norm_num))
    have g4519 : 4519 ∈ P := S1 4519 (by norm_num) (by norm_num) (hnz (by norm_num)) 352481 g352481 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4519 g4519 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 8852) h  -- d = 8852: 17 | 2^8852+1, 82619+1
    rw [show (2:ℕ) ^ 8852 = (2 ^ 200) ^ 44 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g495713 : 495713 ∈ P := S2 495713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 495713 (by norm_num))
    have g82619 : 82619 ∈ P := S1 82619 (by norm_num) (by norm_num) (hnz (by norm_num)) 495713 g495713 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 82619 g82619 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9068) h  -- d = 9068: 5^2 | 326449+1
    rw [show (2:ℕ) ^ 9068 = (2 ^ 200) ^ 45 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g326449 : 326449 ∈ P := S2 326449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 326449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 326449 g326449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9124) h  -- d = 9124: 7 | 36497+1, 547441+1
    rw [show (2:ℕ) ^ 9124 = (2 ^ 200) ^ 45 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36497 : 36497 ∈ P := S2 36497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36497 (by norm_num))
    have g547441 : 547441 ∈ P := S2 547441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 547441 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 36497 g36497 547441 g547441 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9172) h  -- d = 9172: 5 | 1137329+1, 389+1
    rw [show (2:ℕ) ^ 9172 = (2 ^ 200) ^ 45 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1137329 : 1137329 ∈ P := S2 1137329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1137329 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1137329 g1137329 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9388) h  -- d = 9388: 7 | 112657+1, 13+1
    rw [show (2:ℕ) ^ 9388 = (2 ^ 200) ^ 46 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g112657 : 112657 ∈ P := S2 112657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112657 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 112657 g112657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 112657 g112657 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9572) h  -- d = 9572: 5^2 | 5590049+1
    rw [show (2:ℕ) ^ 9572 = (2 ^ 200) ^ 47 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5590049 : 5590049 ∈ P := S2 5590049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5590049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5590049 g5590049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9692) h  -- d = 9692: 11^2 | 193841+1
    rw [show (2:ℕ) ^ 9692 = (2 ^ 200) ^ 48 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g193841 : 193841 ∈ P := S2 193841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 193841 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 193841 g193841 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9748) h  -- d = 9748: 17 | 2^9748+1, 67+1
    rw [show (2:ℕ) ^ 9748 = (2 ^ 200) ^ 48 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38993 : 38993 ∈ P := S2 38993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38993 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 38993 g38993 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9788) h  -- d = 9788: 5 | 59+1, 79+1
    rw [show (2:ℕ) ^ 9788 = (2 ^ 200) ^ 48 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g195761 : 195761 ∈ P := S2 195761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 195761 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 195761 g195761 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 195761 g195761 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9892) h  -- d = 9892: 5 | 39569+1, 1319+1
    rw [show (2:ℕ) ^ 9892 = (2 ^ 200) ^ 49 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39569 : 39569 ∈ P := S2 39569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39569 (by norm_num))
    have g1319 : 1319 ∈ P := S1 1319 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 1319 g1319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 9908) h  -- d = 9908: 5^2 | 349+1
    rw [show (2:ℕ) ^ 9908 = (2 ^ 200) ^ 49 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2694977 : 2694977 ∈ P := S2 2694977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2694977 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 2694977 g2694977 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10012) h  -- d = 10012: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 10012 = (2 ^ 200) ^ 50 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g400481 : 400481 ∈ P := S2 400481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 400481 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 400481 g400481 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem hd5e69c1_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({10084, 10172, 10204, 10228, 10316, 10364, 10436, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 10996, 11156, 11164, 11188, 11276, 11372, 11428, 11516, 11548, 11612} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10084) h  -- d = 10084: 5 | 1129409+1, 7986529+1
    rw [show (2:ℕ) ^ 10084 = (2 ^ 200) ^ 50 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1129409 : 1129409 ∈ P := S2 1129409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1129409 (by norm_num))
    have g7986529 : 7986529 ∈ P := S2 7986529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7986529 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1129409 g1129409 7986529 g7986529 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10172) h  -- d = 10172: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 10172 = (2 ^ 200) ^ 50 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g691697 : 691697 ∈ P := S2 691697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691697 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 691697 g691697 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10204) h  -- d = 10204: 5^2 | 149+1
    rw [show (2:ℕ) ^ 10204 = (2 ^ 200) ^ 51 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1224481 : 1224481 ∈ P := S2 1224481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1224481 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 1224481 g1224481 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10228) h  -- d = 10228: 17 | 2^10228+1, 883+1
    rw [show (2:ℕ) ^ 10228 = (2 ^ 200) ^ 51 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g245473 : 245473 ∈ P := S2 245473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 245473 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 245473 g245473 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 883 g883 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10316) h  -- d = 10316: 131 | 82529+1, 101917+1
    rw [show (2:ℕ) ^ 10316 = (2 ^ 200) ^ 51 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g82529 : 82529 ∈ P := S2 82529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82529 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 82529 g82529 101917 g101917 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10364) h  -- d = 10364: 5 | 389+1, 1279+1
    rw [show (2:ℕ) ^ 10364 = (2 ^ 200) ^ 51 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1948433 : 1948433 ∈ P := S2 1948433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1948433 (by norm_num))
    have g2557 : 2557 ∈ P := S1 2557 (by norm_num) (by norm_num) (hnz (by norm_num)) 1948433 g1948433 (by norm_num)
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 2557 g2557 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1279 g1279 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10436) h  -- d = 10436: 5 | 21790369+1, 389+1
    rw [show (2:ℕ) ^ 10436 = (2 ^ 200) ^ 52 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21790369 : 21790369 ∈ P := S2 21790369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21790369 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21790369 g21790369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10532) h  -- d = 10532: 5 | 719+1, 389+1
    rw [show (2:ℕ) ^ 10532 = (2 ^ 200) ^ 52 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1137457 : 1137457 ∈ P := S2 1137457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1137457 (by norm_num))
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1137457 g1137457 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 719 g719 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10588) h  -- d = 10588: 5 | 169409+1, 389+1
    rw [show (2:ℕ) ^ 10588 = (2 ^ 200) ^ 52 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169409 : 169409 ∈ P := S2 169409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 169409 g169409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10684) h  -- d = 10684: 11 | 131+1, 1583+1
    rw [show (2:ℕ) ^ 10684 = (2 ^ 200) ^ 53 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g683777 : 683777 ∈ P := S2 683777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 683777 (by norm_num))
    have g113963 : 113963 ∈ P := S1 113963 (by norm_num) (by norm_num) (hnz (by norm_num)) 683777 g683777 (by norm_num)
    have g9497 : 9497 ∈ P := S1 9497 (by norm_num) (by norm_num) (hnz (by norm_num)) 113963 g113963 (by norm_num)
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 9497 g9497 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 1583 g1583 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10732) h  -- d = 10732: 5 | 42929+1, 389+1
    rw [show (2:ℕ) ^ 10732 = (2 ^ 200) ^ 53 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42929 : 42929 ∈ P := S2 42929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42929 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 42929 g42929 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10796) h  -- d = 10796: 17 | 2^10796+1, 345473+1
    rw [show (2:ℕ) ^ 10796 = (2 ^ 200) ^ 53 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g345473 : 345473 ∈ P := S2 345473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 345473 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 345473 g345473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10876) h  -- d = 10876: 7 | 1305121+1, 13+1
    rw [show (2:ℕ) ^ 10876 = (2 ^ 200) ^ 54 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1305121 : 1305121 ∈ P := S2 1305121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1305121 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1305121 g1305121 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1305121 g1305121 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10916) h  -- d = 10916: 5 | 742289+1, 109+1
    rw [show (2:ℕ) ^ 10916 = (2 ^ 200) ^ 54 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g742289 : 742289 ∈ P := S2 742289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 742289 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 742289 g742289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 742289 g742289 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10924) h  -- d = 10924: 5 | 297469+1, 389+1
    rw [show (2:ℕ) ^ 10924 = (2 ^ 200) ^ 54 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7734193 : 7734193 ∈ P := S2 7734193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7734193 (by norm_num))
    have g297469 : 297469 ∈ P := S1 297469 (by norm_num) (by norm_num) (hnz (by norm_num)) 7734193 g7734193 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 297469 g297469 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 10996) h  -- d = 10996: 5 | 59+1, 389+1
    rw [show (2:ℕ) ^ 10996 = (2 ^ 200) ^ 54 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g175937 : 175937 ∈ P := S2 175937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 175937 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 175937 g175937 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11156) h  -- d = 11156: 17 | 2^11156+1, 271+1
    rw [show (2:ℕ) ^ 11156 = (2 ^ 200) ^ 55 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133873 : 133873 ∈ P := S2 133873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133873 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 133873 g133873 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11164) h  -- d = 11164: 23 | 2851+1, 827+1
    rw [show (2:ℕ) ^ 11164 = (2 ^ 200) ^ 55 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g44657 : 44657 ∈ P := S2 44657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44657 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 44657 g44657 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 827 g827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11188) h  -- d = 11188: 5 | 7459+1, 67129+1
    rw [show (2:ℕ) ^ 11188 = (2 ^ 200) ^ 55 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g44753 : 44753 ∈ P := S2 44753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44753 (by norm_num))
    have g7459 : 7459 ∈ P := S1 7459 (by norm_num) (by norm_num) (hnz (by norm_num)) 44753 g44753 (by norm_num)
    have g134257 : 134257 ∈ P := S2 134257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 134257 (by norm_num))
    have g67129 : 67129 ∈ P := S1 67129 (by norm_num) (by norm_num) (hnz (by norm_num)) 134257 g134257 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7459 g7459 67129 g67129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11276) h  -- d = 11276: 5^2 | 541249+1
    rw [show (2:ℕ) ^ 11276 = (2 ^ 200) ^ 56 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g541249 : 541249 ∈ P := S2 541249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 541249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 541249 g541249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11372) h  -- d = 11372: 5 | 59+1, 389+1
    rw [show (2:ℕ) ^ 11372 = (2 ^ 200) ^ 56 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90977 : 90977 ∈ P := S2 90977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90977 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 90977 g90977 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11428) h  -- d = 11428: 5 | 411409+1, 389+1
    rw [show (2:ℕ) ^ 11428 = (2 ^ 200) ^ 57 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g411409 : 411409 ∈ P := S2 411409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411409 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 411409 g411409 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11516) h  -- d = 11516: 31 | 2851+1, 929+1
    rw [show (2:ℕ) ^ 11516 = (2 ^ 200) ^ 57 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13082177 : 13082177 ∈ P := S2 13082177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13082177 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 13082177 g13082177 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11548) h  -- d = 11548: 31 | 7113569+1, 2851+1
    rw [show (2:ℕ) ^ 11548 = (2 ^ 200) ^ 57 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7113569 : 7113569 ∈ P := S2 7113569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7113569 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 7113569 g7113569 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 11612) h  -- d = 11612: 5^2 | 1207649+1
    rw [show (2:ℕ) ^ 11612 = (2 ^ 200) ^ 58 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1207649 : 1207649 ∈ P := S2 1207649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1207649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1207649 g1207649 (by norm_num)

theorem hd5e69c1_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({412, 428, 436, 452, 508, 548, 604, 628, 652, 716, 724, 788, 892, 908, 932, 1076, 1084, 1108, 1172, 1252, 1324, 1388, 1396, 1468, 1492} : Finset ℕ) ∪
      ({1604, 1636, 1756, 1796, 1844, 1868, 1916, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2452, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908} : Finset ℕ) ∪
      ({2932, 2972, 3028, 3076, 3092, 3188, 3244, 3284, 3292, 3316, 3356, 3412, 3428, 3508, 3628, 3644, 3748, 3788, 3868, 4084, 4132, 4204, 4348, 4364, 4372} : Finset ℕ) ∪
      ({4412, 4436, 4492, 4516, 4684, 4868, 4924, 4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5444, 5492, 5524, 5692, 5716, 5732, 5804, 5812, 5836} : Finset ℕ) ∪
      ({5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676, 6884, 6932, 7108, 7132, 7324, 7444, 7468, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988} : Finset ℕ) ∪
      ({7996, 8212, 8276, 8324, 8332, 8356, 8396, 8452, 8524, 8572, 8612, 8644, 8812, 8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012} : Finset ℕ) ∪
      ({10084, 10172, 10204, 10228, 10316, 10364, 10436, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 10996, 11156, 11164, 11188, 11276, 11372, 11428, 11516, 11548, 11612} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) | h
  · exact hd5e69c1_c0 hP h3P E d h
  · exact hd5e69c1_c1 hP h3P E d h
  · exact hd5e69c1_c2 hP h3P E d h
  · exact hd5e69c1_c3 hP h3P E d h
  · exact hd5e69c1_c4 hP h3P E d h
  · exact hd5e69c1_c5 hP h3P E d h
  · exact hd5e69c1_c6 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 b9 b10 b11 b12 b13 b14 => ?_⟩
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
  have t1 := hd5e69c1_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({103, 107, 109, 113, 127, 137, 151, 157, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277, 293, 313, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 479, 547, 571, 577, 587, 593, 599, 607, 613} ∪
      {617, 631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 797, 811, 821, 823, 829, 839, 853, 857, 877, 907, 911, 937, 947, 967, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171} ∪
      {1217, 1231, 1249, 1259, 1277, 1279, 1297, 1301, 1303, 1319, 1327, 1361, 1373, 1381, 1423, 1429, 1433, 1451, 1453, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1867, 1879, 1889, 1949} ∪
      {1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2089, 2099, 2113, 2131, 2143, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2609, 2633, 2647, 2671} ∪
      {2683, 2699, 2719, 2729, 2731, 2749, 2789, 2791, 2797, 2819, 2843, 2857, 2879, 2887, 2903} : Finset ℕ),
      4 * k ∈ (({412, 428, 436, 452, 508, 548, 604, 628, 652, 716, 724, 788, 892, 908, 932, 1076, 1084, 1108, 1172, 1252, 1324, 1388, 1396, 1468, 1492} : Finset ℕ) ∪
      ({1604, 1636, 1756, 1796, 1844, 1868, 1916, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2452, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908} : Finset ℕ) ∪
      ({2932, 2972, 3028, 3076, 3092, 3188, 3244, 3284, 3292, 3316, 3356, 3412, 3428, 3508, 3628, 3644, 3748, 3788, 3868, 4084, 4132, 4204, 4348, 4364, 4372} : Finset ℕ) ∪
      ({4412, 4436, 4492, 4516, 4684, 4868, 4924, 4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5444, 5492, 5524, 5692, 5716, 5732, 5804, 5812, 5836} : Finset ℕ) ∪
      ({5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676, 6884, 6932, 7108, 7132, 7324, 7444, 7468, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988} : Finset ℕ) ∪
      ({7996, 8212, 8276, 8324, 8332, 8356, 8396, 8452, 8524, 8572, 8612, 8644, 8812, 8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012} : Finset ℕ) ∪
      ({10084, 10172, 10204, 10228, 10316, 10364, 10436, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 10996, 11156, 11164, 11188, 11276, 11372, 11428, 11516, 11548, 11612} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({103, 107, 109, 113, 127, 137, 151, 157, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277, 293, 313, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 479, 547, 571, 577, 587, 593, 599, 607, 613} ∪
      {617, 631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 797, 811, 821, 823, 829, 839, 853, 857, 877, 907, 911, 937, 947, 967, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171} ∪
      {1217, 1231, 1249, 1259, 1277, 1279, 1297, 1301, 1303, 1319, 1327, 1361, 1373, 1381, 1423, 1429, 1433, 1451, 1453, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1867, 1879, 1889, 1949} ∪
      {1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083, 2089, 2099, 2113, 2131, 2143, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2609, 2633, 2647, 2671} ∪
      {2683, 2699, 2719, 2729, 2731, 2749, 2789, 2791, 2797, 2819, 2843, 2857, 2879, 2887, 2903} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 1112 = 556
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1
