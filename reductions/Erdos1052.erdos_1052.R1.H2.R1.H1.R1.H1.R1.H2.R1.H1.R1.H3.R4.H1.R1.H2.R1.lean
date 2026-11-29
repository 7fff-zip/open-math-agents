import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 11, a = padicValNat 2 n = 8 mod 16, a >= 262, and a satisfies the other conditions of the parent hypothesis)
-- by whether a = padicValNat 2 n is an odd multiple of 472 (the smallest class d = 8 mod 16 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^11 + 1) prod (p + 1) = 2^(a+1) 3^11 prod p over the simple primes p.
-- Since a = 8 mod 16, only classes d = 8 mod 16 matter. The new classes d = 8k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 16k <> 8k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   hd896dbc_sieve: a is no odd multiple of any of 222 new values d = 8 mod 16, 42088 <= d <= 94648,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^11 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (158), a prime dividing both 2^d+1 and some p+1 (2), a square dividing some p+1 (52), a prime dividing both 3^11+1 and some p+1 (10).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 944 = 472.   H2 (OPEN): a mod 944 <> 472.
-- Both keep all parent conditions except the parent's list of k (classes 8k up to 41896), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (x64_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 944 = 472.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 944 = 472 →
    (∀ k ∈ ({5261, 5273, 5309, 5329, 5333, 5351, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5987, 6073, 6079, 6151, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389} ∪
      {6431, 6469, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057, 7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7577, 7583} ∪
      {7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597, 8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861} ∪
      {8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9371, 9377, 9397, 9419, 9437, 9467, 9479, 9497, 9551, 9587, 9593, 9623, 9679, 9689, 9719, 9739, 9787, 9817, 9901} ∪
      {9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597, 10631, 10651, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11027, 11069, 11087, 11117, 11149, 11243} ∪
      {11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 944 <> 472.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 944 ≠ 472 →
    (∀ k ∈ ({5261, 5273, 5309, 5329, 5333, 5351, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5987, 6073, 6079, 6151, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389} ∪
      {6431, 6469, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057, 7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7577, 7583} ∪
      {7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597, 8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861} ∪
      {8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9371, 9377, 9397, 9419, 9437, 9467, 9479, 9497, 9551, 9587, 9593, 9623, 9679, 9689, 9719, 9739, 9787, 9817, 9901} ∪
      {9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597, 10631, 10651, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11027, 11069, 11087, 11117, 11149, 11243} ∪
      {11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 8 → 53 ≤ p) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem hd896dbc_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({42088, 42184, 42472, 42632, 42664, 42808, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42088) h  -- d = 42088: 11 | 16161793+1, 43+1
    rw [show (2:ℕ) ^ 42088 = (2 ^ 200) ^ 210 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16161793 : 16161793 ∈ P := S2 16161793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16161793 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16161793 g16161793 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42184) h  -- d = 42184: 5 | 79+1, 89+1
    rw [show (2:ℕ) ^ 42184 = (2 ^ 200) ^ 210 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g168737 : 168737 ∈ P := S2 168737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 168737 (by norm_num))
    have g28123 : 28123 ∈ P := S1 28123 (by norm_num) (by norm_num) (hnz (by norm_num)) 168737 g168737 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 28123 g28123 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 28123 g28123 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42472) h  -- d = 42472: 5 | 169889+1, 809+1
    rw [show (2:ℕ) ^ 42472 = (2 ^ 200) ^ 212 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169889 : 169889 ∈ P := S2 169889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169889 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 169889 g169889 809 g809 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42632) h  -- d = 42632: 5 | 1579+1, 79+1
    rw [show (2:ℕ) ^ 42632 = (2 ^ 200) ^ 213 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g341057 : 341057 ∈ P := S2 341057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 341057 (by norm_num))
    have g56843 : 56843 ∈ P := S1 56843 (by norm_num) (by norm_num) (hnz (by norm_num)) 341057 g341057 (by norm_num)
    have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 56843 g56843 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42664) h  -- d = 42664: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 42664 = (2 ^ 200) ^ 213 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6143617 : 6143617 ∈ P := S2 6143617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6143617 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6143617 g6143617 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 42808) h  -- d = 42808: 19 | 151+1, 113+1
    rw [show (2:ℕ) ^ 42808 = (2 ^ 200) ^ 214 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171233 : 171233 ∈ P := S2 171233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171233 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 171233 g171233 (by norm_num)
    have g513697 : 513697 ∈ P := S2 513697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 513697 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 513697 g513697 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43096) h  -- d = 43096: 11 | 43+1, 439+1
    rw [show (2:ℕ) ^ 43096 = (2 ^ 200) ^ 215 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g5861057 : 5861057 ∈ P := S2 5861057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5861057 (by norm_num))
    have g2633 : 2633 ∈ P := S1 2633 (by norm_num) (by norm_num) (hnz (by norm_num)) 5861057 g5861057 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 2633 g2633 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43192) h  -- d = 43192: 43 | 257+1, 1295761+1
    rw [show (2:ℕ) ^ 43192 = (2 ^ 200) ^ 215 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g2591521 : 2591521 ∈ P := S2 2591521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2591521 (by norm_num))
    have g1295761 : 1295761 ∈ P := S1 1295761 (by norm_num) (by norm_num) (hnz (by norm_num)) 2591521 g2591521 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1295761 g1295761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43256) h  -- d = 43256: 11 | 43+1, 6269+1
    rw [show (2:ℕ) ^ 43256 = (2 ^ 200) ^ 216 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g865121 : 865121 ∈ P := S2 865121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865121 (by norm_num))
    have g6269 : 6269 ∈ P := S1 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) 865121 g865121 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6269 g6269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 43304) h  -- d = 43304: 17 | 866081+1, 67+1
    rw [show (2:ℕ) ^ 43304 = (2 ^ 200) ^ 216 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g866081 : 866081 ∈ P := S2 866081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 866081 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 866081 g866081 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44056) h  -- d = 44056: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 44056 = (2 ^ 200) ^ 220 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g528673 : 528673 ∈ P := S2 528673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528673 (by norm_num))
    have g8527 : 8527 ∈ P := S1 8527 (by norm_num) (by norm_num) (hnz (by norm_num)) 528673 g528673 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8527 g8527 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 8527 g8527 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44152) h  -- d = 44152: 29^2 | 176609+1
    rw [show (2:ℕ) ^ 44152 = (2 ^ 200) ^ 220 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g176609 : 176609 ∈ P := S2 176609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 176609 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 176609 g176609 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44504) h  -- d = 44504: 17 | 67+1, 6221+1
    rw [show (2:ℕ) ^ 44504 = (2 ^ 200) ^ 222 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4628417 : 4628417 ∈ P := S2 4628417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4628417 (by norm_num))
    have g771403 : 771403 ∈ P := S1 771403 (by norm_num) (by norm_num) (hnz (by norm_num)) 4628417 g4628417 (by norm_num)
    have g6221 : 6221 ∈ P := S1 6221 (by norm_num) (by norm_num) (hnz (by norm_num)) 771403 g771403 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 6221 g6221 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 44984) h  -- d = 44984: 7 | 899681+1, 83+1
    rw [show (2:ℕ) ^ 44984 = (2 ^ 200) ^ 224 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g899681 : 899681 ∈ P := S2 899681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 899681 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 899681 g899681 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45208) h  -- d = 45208: 7 | 58967+1, 83+1
    rw [show (2:ℕ) ^ 45208 = (2 ^ 200) ^ 226 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5424961 : 5424961 ∈ P := S2 5424961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5424961 (by norm_num))
    have g2712481 : 2712481 ∈ P := S1 2712481 (by norm_num) (by norm_num) (hnz (by norm_num)) 5424961 g5424961 (by norm_num)
    have g58967 : 58967 ∈ P := S1 58967 (by norm_num) (by norm_num) (hnz (by norm_num)) 2712481 g2712481 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 58967 g58967 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45224) h  -- d = 45224: 11^2 | 241+1
    rw [show (2:ℕ) ^ 45224 = (2 ^ 200) ^ 226 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5969569 : 5969569 ∈ P := S2 5969569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5969569 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 5969569 g5969569 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45352) h  -- d = 45352: 7 | 6047+1, 83+1
    rw [show (2:ℕ) ^ 45352 = (2 ^ 200) ^ 226 * 2 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g181409 : 181409 ∈ P := S2 181409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 181409 (by norm_num))
    have g6047 : 6047 ∈ P := S1 6047 (by norm_num) (by norm_num) (hnz (by norm_num)) 181409 g181409 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6047 g6047 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 45928) h  -- d = 45928: 67 | 3^11+1, 183713+1
    rw [show (2:ℕ) ^ 45928 = (2 ^ 200) ^ 229 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g183713 : 183713 ∈ P := S2 183713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183713 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 183713 g183713 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46568) h  -- d = 46568: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 46568 = (2 ^ 200) ^ 232 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 232 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41724929 : 41724929 ∈ P := S2 41724929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41724929 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 41724929 g41724929 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 41724929 g41724929 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46744) h  -- d = 46744: 5^2 | 9349+1
    rw [show (2:ℕ) ^ 46744 = (2 ^ 200) ^ 233 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 233 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g560929 : 560929 ∈ P := S2 560929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 560929 (by norm_num))
    have g56093 : 56093 ∈ P := S1 56093 (by norm_num) (by norm_num) (hnz (by norm_num)) 560929 g560929 (by norm_num)
    have g9349 : 9349 ∈ P := S1 9349 (by norm_num) (by norm_num) (hnz (by norm_num)) 56093 g56093 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9349 g9349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46856) h  -- d = 46856: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 46856 = (2 ^ 200) ^ 234 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g562273 : 562273 ∈ P := S2 562273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 562273 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 562273 g562273 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 46888) h  -- d = 46888: 5 | 1687969+1, 179+1
    rw [show (2:ℕ) ^ 46888 = (2 ^ 200) ^ 234 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1687969 : 1687969 ∈ P := S2 1687969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1687969 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1687969 g1687969 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1687969 g1687969 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47176) h  -- d = 47176: 5^2 | 6982049+1
    rw [show (2:ℕ) ^ 47176 = (2 ^ 200) ^ 235 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 235 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6982049 : 6982049 ∈ P := S2 6982049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6982049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6982049 g6982049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47512) h  -- d = 47512: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 47512 = (2 ^ 200) ^ 237 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g1330337 : 1330337 ∈ P := S2 1330337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1330337 (by norm_num))
    have g221723 : 221723 ∈ P := S1 221723 (by norm_num) (by norm_num) (hnz (by norm_num)) 1330337 g1330337 (by norm_num)
    have g2053 : 2053 ∈ P := S1 2053 (by norm_num) (by norm_num) (hnz (by norm_num)) 221723 g221723 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2053 g2053 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47624) h  -- d = 47624: 7 | 1523969+1, 41+1
    rw [show (2:ℕ) ^ 47624 = (2 ^ 200) ^ 238 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1523969 : 1523969 ∈ P := S2 1523969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1523969 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1523969 g1523969 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1523969 g1523969 41 g41 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({47896, 48584, 48632, 49208, 49768, 49928, 49976, 50296, 50488, 50536, 50632, 50936, 50984, 51032, 51112, 51448, 51752, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47896) h  -- d = 47896: 11 | 43+1, 266089+1
    rw [show (2:ℕ) ^ 47896 = (2 ^ 200) ^ 239 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g4789601 : 4789601 ∈ P := S2 4789601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4789601 (by norm_num))
    have g266089 : 266089 ∈ P := S1 266089 (by norm_num) (by norm_num) (hnz (by norm_num)) 4789601 g4789601 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 266089 g266089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48584) h  -- d = 48584: 11 | 388673+1, 43+1
    rw [show (2:ℕ) ^ 48584 = (2 ^ 200) ^ 242 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g388673 : 388673 ∈ P := S2 388673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388673 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 388673 g388673 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48632) h  -- d = 48632: 7 | 1063+1, 83+1
    rw [show (2:ℕ) ^ 48632 = (2 ^ 200) ^ 243 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g389057 : 389057 ∈ P := S2 389057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 389057 (by norm_num))
    have g1063 : 1063 ∈ P := S1 1063 (by norm_num) (by norm_num) (hnz (by norm_num)) 389057 g389057 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063 g1063 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49208) h  -- d = 49208: 11 | 37004417+1, 43+1
    rw [show (2:ℕ) ^ 49208 = (2 ^ 200) ^ 246 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37004417 : 37004417 ∈ P := S2 37004417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37004417 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37004417 g37004417 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49768) h  -- d = 49768: 11 | 43+1, 6270769+1
    rw [show (2:ℕ) ^ 49768 = (2 ^ 200) ^ 248 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g12541537 : 12541537 ∈ P := S2 12541537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12541537 (by norm_num))
    have g6270769 : 6270769 ∈ P := S1 6270769 (by norm_num) (by norm_num) (hnz (by norm_num)) 12541537 g12541537 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 6270769 g6270769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49928) h  -- d = 49928: 17 | 11982721+1, 67+1
    rw [show (2:ℕ) ^ 49928 = (2 ^ 200) ^ 249 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11982721 : 11982721 ∈ P := S2 11982721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11982721 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11982721 g11982721 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49976) h  -- d = 49976: 13^2 | 24988001+1
    rw [show (2:ℕ) ^ 49976 = (2 ^ 200) ^ 249 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24988001 : 24988001 ∈ P := S2 24988001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24988001 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 24988001 g24988001 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50296) h  -- d = 50296: 5 | 19+1, 2269+1
    rw [show (2:ℕ) ^ 50296 = (2 ^ 200) ^ 251 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g603553 : 603553 ∈ P := S2 603553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 603553 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 603553 g603553 (by norm_num)
    have g2269 : 2269 ∈ P := S1 2269 (by norm_num) (by norm_num) (hnz (by norm_num)) 603553 g603553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 2269 g2269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50488) h  -- d = 50488: 7^2 | 97+1
    rw [show (2:ℕ) ^ 50488 = (2 ^ 200) ^ 252 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201953 : 201953 ∈ P := S2 201953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201953 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 201953 g201953 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50536) h  -- d = 50536: 5 | 1965289+1, 59+1
    rw [show (2:ℕ) ^ 50536 = (2 ^ 200) ^ 252 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35375201 : 35375201 ∈ P := S2 35375201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35375201 (by norm_num))
    have g1965289 : 1965289 ∈ P := S1 1965289 (by norm_num) (by norm_num) (hnz (by norm_num)) 35375201 g35375201 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1965289 g1965289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1965289 g1965289 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50632) h  -- d = 50632: 43 | 257+1, 202529+1
    rw [show (2:ℕ) ^ 50632 = (2 ^ 200) ^ 253 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g202529 : 202529 ∈ P := S2 202529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202529 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 202529 g202529 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50936) h  -- d = 50936: 5^2 | 23838049+1
    rw [show (2:ℕ) ^ 50936 = (2 ^ 200) ^ 254 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23838049 : 23838049 ∈ P := S2 23838049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23838049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 23838049 g23838049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50984) h  -- d = 50984: 53 | 2753137+1, 76001+1
    rw [show (2:ℕ) ^ 50984 = (2 ^ 200) ^ 254 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5506273 : 5506273 ∈ P := S2 5506273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5506273 (by norm_num))
    have g2753137 : 2753137 ∈ P := S1 2753137 (by norm_num) (by norm_num) (hnz (by norm_num)) 5506273 g5506273 (by norm_num)
    have g24472321 : 24472321 ∈ P := S2 24472321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24472321 (by norm_num))
    have g76001 : 76001 ∈ P := S1 76001 (by norm_num) (by norm_num) (hnz (by norm_num)) 24472321 g24472321 (by norm_num)
    exact absurd (S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 2753137 g2753137 76001 g76001 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51032) h  -- d = 51032: 5^2 | 5817649+1
    rw [show (2:ℕ) ^ 51032 = (2 ^ 200) ^ 255 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11635297 : 11635297 ∈ P := S2 11635297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11635297 (by norm_num))
    have g5817649 : 5817649 ∈ P := S1 5817649 (by norm_num) (by norm_num) (hnz (by norm_num)) 11635297 g11635297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5817649 g5817649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51112) h  -- d = 51112: 11 | 22284833+1, 43+1
    rw [show (2:ℕ) ^ 51112 = (2 ^ 200) ^ 255 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22284833 : 22284833 ∈ P := S2 22284833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22284833 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 22284833 g22284833 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51448) h  -- d = 51448: 67 | 3^11+1, 4321633+1
    rw [show (2:ℕ) ^ 51448 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4321633 : 4321633 ∈ P := S2 4321633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4321633 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 4321633 g4321633 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51752) h  -- d = 51752: 17 | 414017+1, 67+1
    rw [show (2:ℕ) ^ 51752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g414017 : 414017 ∈ P := S2 414017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414017 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 414017 g414017 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51784) h  -- d = 51784: 5 | 229+1, 19+1
    rw [show (2:ℕ) ^ 51784 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38734433 : 38734433 ∈ P := S2 38734433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38734433 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 38734433 g38734433 (by norm_num)
    have g9397 : 9397 ∈ P := S1 9397 (by norm_num) (by norm_num) (hnz (by norm_num)) 38734433 g38734433 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 9397 g9397 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51848) h  -- d = 51848: 43 | 257+1, 14724833+1
    rw [show (2:ℕ) ^ 51848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g14724833 : 14724833 ∈ P := S2 14724833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14724833 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 14724833 g14724833 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52456) h  -- d = 52456: 5 | 89+1, 419+1
    rw [show (2:ℕ) ^ 52456 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15736801 : 15736801 ∈ P := S2 15736801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15736801 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 15736801 g15736801 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 15736801 g15736801 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52552) h  -- d = 52552: 7^2 | 210209+1
    rw [show (2:ℕ) ^ 52552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g210209 : 210209 ∈ P := S2 210209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 210209 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 210209 g210209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52856) h  -- d = 52856: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 52856 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g6131297 : 6131297 ∈ P := S2 6131297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6131297 (by norm_num))
    have g7459 : 7459 ∈ P := S1 7459 (by norm_num) (by norm_num) (hnz (by norm_num)) 6131297 g6131297 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 7459 g7459 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53224) h  -- d = 53224: 5^2 | 13799+1
    rw [show (2:ℕ) ^ 53224 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1490273 : 1490273 ∈ P := S2 1490273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1490273 (by norm_num))
    have g82793 : 82793 ∈ P := S1 82793 (by norm_num) (by norm_num) (hnz (by norm_num)) 1490273 g1490273 (by norm_num)
    have g13799 : 13799 ∈ P := S1 13799 (by norm_num) (by norm_num) (hnz (by norm_num)) 82793 g82793 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13799 g13799 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53512) h  -- d = 53512: 7 | 5779297+1, 13+1
    rw [show (2:ℕ) ^ 53512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5779297 : 5779297 ∈ P := S2 5779297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5779297 (by norm_num))
    have g4495009 : 4495009 ∈ P := S2 4495009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4495009 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4495009 g4495009 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5779297 g5779297 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53528) h  -- d = 53528: 5 | 1579+1, 19+1
    rw [show (2:ℕ) ^ 53528 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1070561 : 1070561 ∈ P := S2 1070561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1070561 (by norm_num))
    have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 1070561 g1070561 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 1070561 g1070561 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928, 56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53608) h  -- d = 53608: 5^2 | 24445249+1
    rw [show (2:ℕ) ^ 53608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24445249 : 24445249 ∈ P := S2 24445249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24445249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24445249 g24445249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53864) h  -- d = 53864: 5 | 179+1, 79+1
    rw [show (2:ℕ) ^ 53864 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1292737 : 1292737 ∈ P := S2 1292737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1292737 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1292737 g1292737 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 1292737 g1292737 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54088) h  -- d = 54088: 7 | 865409+1, 13+1
    rw [show (2:ℕ) ^ 54088 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g865409 : 865409 ∈ P := S2 865409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865409 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 865409 g865409 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 865409 g865409 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54328) h  -- d = 54328: 5 | 3019+1, 19+1
    rw [show (2:ℕ) ^ 54328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g217313 : 217313 ∈ P := S2 217313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 217313 (by norm_num))
    have g12073 : 12073 ∈ P := S1 12073 (by norm_num) (by norm_num) (hnz (by norm_num)) 217313 g217313 (by norm_num)
    have g6037 : 6037 ∈ P := S1 6037 (by norm_num) (by norm_num) (hnz (by norm_num)) 12073 g12073 (by norm_num)
    have g3019 : 3019 ∈ P := S1 3019 (by norm_num) (by norm_num) (hnz (by norm_num)) 6037 g6037 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019 g3019 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3019 g3019 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54344) h  -- d = 54344: 7^2 | 1739009+1
    rw [show (2:ℕ) ^ 54344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1739009 : 1739009 ∈ P := S2 1739009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1739009 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1739009 g1739009 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54584) h  -- d = 54584: 7 | 436673+1, 83+1
    rw [show (2:ℕ) ^ 54584 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g436673 : 436673 ∈ P := S2 436673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 436673 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 436673 g436673 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54632) h  -- d = 54632: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 54632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2622337 : 2622337 ∈ P := S2 2622337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2622337 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 2622337 g2622337 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g35437 : 35437 ∈ P := S1 35437 (by norm_num) (by norm_num) (hnz (by norm_num)) 2622337 g2622337 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 35437 g35437 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54664) h  -- d = 54664: 11 | 218657+1, 43+1
    rw [show (2:ℕ) ^ 54664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g218657 : 218657 ∈ P := S2 218657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 218657 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 218657 g218657 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54728) h  -- d = 54728: 5 | 8009+1, 89+1
    rw [show (2:ℕ) ^ 54728 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g656737 : 656737 ∈ P := S2 656737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 656737 (by norm_num))
    have g8009 : 8009 ∈ P := S1 8009 (by norm_num) (by norm_num) (hnz (by norm_num)) 656737 g656737 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 8009 g8009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8009 g8009 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54952) h  -- d = 54952: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 54952 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14727137 : 14727137 ∈ P := S2 14727137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14727137 (by norm_num))
    have g2454523 : 2454523 ∈ P := S1 2454523 (by norm_num) (by norm_num) (hnz (by norm_num)) 14727137 g14727137 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 2454523 g2454523 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    have g3547 : 3547 ∈ P := S1 3547 (by norm_num) (by norm_num) (hnz (by norm_num)) 2454523 g2454523 (by norm_num)
    have g887 : 887 ∈ P := S1 887 (by norm_num) (by norm_num) (hnz (by norm_num)) 3547 g3547 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 887 g887 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54968) h  -- d = 54968: 5^2 | 1978849+1
    rw [show (2:ℕ) ^ 54968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1978849 : 1978849 ∈ P := S2 1978849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1978849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1978849 g1978849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55064) h  -- d = 55064: 7 | 24877+1, 1777+1
    rw [show (2:ℕ) ^ 55064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37663777 : 37663777 ∈ P := S2 37663777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37663777 (by norm_num))
    have g24877 : 24877 ∈ P := S1 24877 (by norm_num) (by norm_num) (hnz (by norm_num)) 37663777 g37663777 (by norm_num)
    have g1777 : 1777 ∈ P := S1 1777 (by norm_num) (by norm_num) (hnz (by norm_num)) 24877 g24877 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24877 g24877 1777 g1777 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55288) h  -- d = 55288: 7 | 8846081+1, 83+1
    rw [show (2:ℕ) ^ 55288 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8846081 : 8846081 ∈ P := S2 8846081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8846081 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8846081 g8846081 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55768) h  -- d = 55768: 5 | 3529+1, 5689+1
    rw [show (2:ℕ) ^ 55768 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40152961 : 40152961 ∈ P := S2 40152961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40152961 (by norm_num))
    have g3529 : 3529 ∈ P := S1 3529 (by norm_num) (by norm_num) (hnz (by norm_num)) 40152961 g40152961 (by norm_num)
    have g5689 : 5689 ∈ P := S1 5689 (by norm_num) (by norm_num) (hnz (by norm_num)) 40152961 g40152961 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3529 g3529 5689 g5689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55928) h  -- d = 55928: 67 | 3^11+1, 4194601+1
    rw [show (2:ℕ) ^ 55928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16778401 : 16778401 ∈ P := S2 16778401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16778401 (by norm_num))
    have g8389201 : 8389201 ∈ P := S1 8389201 (by norm_num) (by norm_num) (hnz (by norm_num)) 16778401 g16778401 (by norm_num)
    have g4194601 : 4194601 ∈ P := S1 4194601 (by norm_num) (by norm_num) (hnz (by norm_num)) 8389201 g8389201 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 4194601 g4194601 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56008) h  -- d = 56008: 17 | 6272897+1, 67+1
    rw [show (2:ℕ) ^ 56008 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6272897 : 6272897 ∈ P := S2 6272897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6272897 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272897 g6272897 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56104) h  -- d = 56104: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 56104 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1570913 : 1570913 ∈ P := S2 1570913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1570913 (by norm_num))
    have g9697 : 9697 ∈ P := S1 9697 (by norm_num) (by norm_num) (hnz (by norm_num)) 1570913 g1570913 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 9697 g9697 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56152) h  -- d = 56152: 11 | 10331969+1, 43+1
    rw [show (2:ℕ) ^ 56152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10331969 : 10331969 ∈ P := S2 10331969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10331969 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331969 g10331969 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56344) h  -- d = 56344: 7 | 676129+1, 13+1
    rw [show (2:ℕ) ^ 56344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g676129 : 676129 ∈ P := S2 676129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 676129 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 676129 g676129 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 676129 g676129 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56456) h  -- d = 56456: 7^2 | 677473+1
    rw [show (2:ℕ) ^ 56456 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g677473 : 677473 ∈ P := S2 677473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 677473 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 677473 g677473 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56552) h  -- d = 56552: 11 | 43+1, 213641+1
    rw [show (2:ℕ) ^ 56552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3845537 : 3845537 ∈ P := S2 3845537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3845537 (by norm_num))
    have g213641 : 213641 ∈ P := S1 213641 (by norm_num) (by norm_num) (hnz (by norm_num)) 3845537 g3845537 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 213641 g213641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56968) h  -- d = 56968: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 56968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227873 : 227873 ∈ P := S2 227873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227873 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 227873 g227873 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 227873 g227873 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57416) h  -- d = 57416: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 57416 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3904289 : 3904289 ∈ P := S2 3904289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3904289 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3904289 g3904289 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58568) h  -- d = 58568: 11^2 | 2903+1
    rw [show (2:ℕ) ^ 58568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4685441 : 4685441 ∈ P := S2 4685441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4685441 (by norm_num))
    have g2903 : 2903 ∈ P := S1 2903 (by norm_num) (by norm_num) (hnz (by norm_num)) 4685441 g4685441 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2903 g2903 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58664) h  -- d = 58664: 67 | 3^11+1, 1407937+1
    rw [show (2:ℕ) ^ 58664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1407937 : 1407937 ∈ P := S2 1407937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1407937 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1407937 g1407937 (by norm_num)

theorem hd896dbc_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({58936, 59288, 60296, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984, 63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58936) h  -- d = 58936: 19 | 10136993+1, 4518427+1
    rw [show (2:ℕ) ^ 58936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10136993 : 10136993 ∈ P := S2 10136993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10136993 (by norm_num))
    have g27110561 : 27110561 ∈ P := S2 27110561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27110561 (by norm_num))
    have g4518427 : 4518427 ∈ P := S1 4518427 (by norm_num) (by norm_num) (hnz (by norm_num)) 27110561 g27110561 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10136993 g10136993 4518427 g4518427 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59288) h  -- d = 59288: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 59288 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4743041 : 4743041 ∈ P := S2 4743041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4743041 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 4743041 g4743041 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60296) h  -- d = 60296: 11 | 43+1, 19381+1
    rw [show (2:ℕ) ^ 60296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 45 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g2170657 : 2170657 ∈ P := S2 2170657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2170657 (by norm_num))
    have g155047 : 155047 ∈ P := S1 155047 (by norm_num) (by norm_num) (hnz (by norm_num)) 2170657 g2170657 (by norm_num)
    have g19381 : 19381 ∈ P := S1 19381 (by norm_num) (by norm_num) (hnz (by norm_num)) 155047 g155047 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 19381 g19381 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60616) h  -- d = 60616: 67 | 3^11+1, 7273921+1
    rw [show (2:ℕ) ^ 60616 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7273921 : 7273921 ∈ P := S2 7273921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7273921 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 7273921 g7273921 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60664) h  -- d = 60664: 19 | 37+1, 26561+1
    rw [show (2:ℕ) ^ 60664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19655137 : 19655137 ∈ P := S2 19655137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19655137 (by norm_num))
    have g9827569 : 9827569 ∈ P := S1 9827569 (by norm_num) (by norm_num) (hnz (by norm_num)) 19655137 g19655137 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 9827569 g9827569 (by norm_num)
    have g26561 : 26561 ∈ P := S1 26561 (by norm_num) (by norm_num) (hnz (by norm_num)) 9827569 g9827569 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 26561 g26561 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60712) h  -- d = 60712: 17 | 67+1, 38011+1
    rw [show (2:ℕ) ^ 60712 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8742529 : 8742529 ∈ P := S2 8742529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8742529 (by norm_num))
    have g38011 : 38011 ∈ P := S1 38011 (by norm_num) (by norm_num) (hnz (by norm_num)) 8742529 g8742529 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 38011 g38011 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60856) h  -- d = 60856: 5 | 2921089+1, 59+1
    rw [show (2:ℕ) ^ 60856 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2921089 : 2921089 ∈ P := S2 2921089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2921089 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2921089 g2921089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2921089 g2921089 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61112) h  -- d = 61112: 5 | 79+1, 29+1
    rw [show (2:ℕ) ^ 61112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g488897 : 488897 ∈ P := S2 488897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 488897 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 488897 g488897 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 488897 g488897 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61736) h  -- d = 61736: 5^2 | 4198049+1
    rw [show (2:ℕ) ^ 61736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4198049 : 4198049 ∈ P := S2 4198049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4198049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4198049 g4198049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62312) h  -- d = 62312: 17 | 1495489+1, 67+1
    rw [show (2:ℕ) ^ 62312 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1495489 : 1495489 ∈ P := S2 1495489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1495489 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1495489 g1495489 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62344) h  -- d = 62344: 5 | 10723169+1, 89+1
    rw [show (2:ℕ) ^ 62344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10723169 : 10723169 ∈ P := S2 10723169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10723169 (by norm_num))
    have g249377 : 249377 ∈ P := S2 249377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 249377 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 249377 g249377 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10723169 g10723169 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62584) h  -- d = 62584: 37 | 6258401+1, 9397+1
    rw [show (2:ℕ) ^ 62584 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6258401 : 6258401 ∈ P := S2 6258401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6258401 (by norm_num))
    have g9397 : 9397 ∈ P := S1 9397 (by norm_num) (by norm_num) (hnz (by norm_num)) 6258401 g6258401 (by norm_num)
    exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6258401 g6258401 9397 g9397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62728) h  -- d = 62728: 5^2 | 27449+1
    rw [show (2:ℕ) ^ 62728 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39142273 : 39142273 ∈ P := S2 39142273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39142273 (by norm_num))
    have g27449 : 27449 ∈ P := S1 27449 (by norm_num) (by norm_num) (hnz (by norm_num)) 39142273 g39142273 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 27449 g27449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62984) h  -- d = 62984: 11 | 755809+1, 43+1
    rw [show (2:ℕ) ^ 62984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 58 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 58 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g755809 : 755809 ∈ P := S2 755809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 755809 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 755809 g755809 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63064) h  -- d = 63064: 7 | 11351521+1, 13+1
    rw [show (2:ℕ) ^ 63064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11351521 : 11351521 ∈ P := S2 11351521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11351521 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 11351521 g11351521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11351521 g11351521 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63592) h  -- d = 63592: 17^2 | 3052417+1
    rw [show (2:ℕ) ^ 63592 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3052417 : 3052417 ∈ P := S2 3052417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3052417 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3052417 g3052417 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63608) h  -- d = 63608: 5 | 15011489+1, 79+1
    rw [show (2:ℕ) ^ 63608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15011489 : 15011489 ∈ P := S2 15011489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15011489 (by norm_num))
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 15011489 g15011489 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 631 g631 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15011489 g15011489 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63704) h  -- d = 63704: 5 | 5860769+1, 195359+1
    rw [show (2:ℕ) ^ 63704 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5860769 : 5860769 ∈ P := S2 5860769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5860769 (by norm_num))
    have g195359 : 195359 ∈ P := S1 195359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5860769 g5860769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5860769 g5860769 195359 g195359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64024) h  -- d = 64024: 7 | 503+1, 83+1
    rw [show (2:ℕ) ^ 64024 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13060897 : 13060897 ∈ P := S2 13060897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13060897 (by norm_num))
    have g503 : 503 ∈ P := S1 503 (by norm_num) (by norm_num) (hnz (by norm_num)) 13060897 g13060897 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 503 g503 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64072) h  -- d = 64072: 13^2 | 1025153+1
    rw [show (2:ℕ) ^ 64072 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1025153 : 1025153 ∈ P := S2 1025153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1025153 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1025153 g1025153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64088) h  -- d = 64088: 5 | 229+1, 4229+1
    rw [show (2:ℕ) ^ 64088 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17431937 : 17431937 ∈ P := S2 17431937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17431937 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 17431937 g17431937 (by norm_num)
    have g4229 : 4229 ∈ P := S1 4229 (by norm_num) (by norm_num) (hnz (by norm_num)) 17431937 g17431937 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 4229 g4229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64312) h  -- d = 64312: 5^2 | 257249+1
    rw [show (2:ℕ) ^ 64312 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257249 : 257249 ∈ P := S2 257249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 257249 g257249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64744) h  -- d = 64744: 257 | 2^64744+1, 11653921+1
    rw [show (2:ℕ) ^ 64744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 67 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 67 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11653921 : 11653921 ∈ P := S2 11653921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11653921 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 11653921 g11653921 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64984) h  -- d = 64984: 7^2 | 5718593+1
    rw [show (2:ℕ) ^ 64984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 68 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5718593 : 5718593 ∈ P := S2 5718593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5718593 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5718593 g5718593 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65368) h  -- d = 65368: 17 | 67+1, 5883121+1
    rw [show (2:ℕ) ^ 65368 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 70 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 70 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g11766241 : 11766241 ∈ P := S2 11766241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11766241 (by norm_num))
    have g5883121 : 5883121 ∈ P := S1 5883121 (by norm_num) (by norm_num) (hnz (by norm_num)) 11766241 g11766241 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5883121 g5883121 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304, 69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 65752) h  -- d = 65752: 11 | 263009+1, 43+1
    rw [show (2:ℕ) ^ 65752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 72 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g263009 : 263009 ∈ P := S2 263009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 263009 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 263009 g263009 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66152) h  -- d = 66152: 17^2 | 1323041+1
    rw [show (2:ℕ) ^ 66152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 74 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1323041 : 1323041 ∈ P := S2 1323041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1323041 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1323041 g1323041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 66328) h  -- d = 66328: 7 | 265313+1, 13+1
    rw [show (2:ℕ) ^ 66328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 75 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g265313 : 265313 ∈ P := S2 265313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 265313 (by norm_num))
    have g6317 : 6317 ∈ P := S1 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) 265313 g265313 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 265313 g265313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67432) h  -- d = 67432: 7 | 2697281+1, 223+1
    rw [show (2:ℕ) ^ 67432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 81 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2697281 : 2697281 ∈ P := S2 2697281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2697281 (by norm_num))
    have g21407 : 21407 ∈ P := S1 21407 (by norm_num) (by norm_num) (hnz (by norm_num)) 2697281 g2697281 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 21407 g21407 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2697281 g2697281 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 67688) h  -- d = 67688: 43 | 257+1, 38183+1
    rw [show (2:ℕ) ^ 67688 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 82 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g2978273 : 2978273 ∈ P := S2 2978273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2978273 (by norm_num))
    have g38183 : 38183 ∈ P := S1 38183 (by norm_num) (by norm_num) (hnz (by norm_num)) 2978273 g2978273 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 38183 g38183 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68344) h  -- d = 68344: 5 | 820129+1, 29+1
    rw [show (2:ℕ) ^ 68344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 85 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g820129 : 820129 ∈ P := S2 820129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 820129 (by norm_num))
    have g5740897 : 5740897 ∈ P := S2 5740897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5740897 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5740897 g5740897 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 820129 g820129 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68504) h  -- d = 68504: 5^2 | 822049+1
    rw [show (2:ℕ) ^ 68504 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 86 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g822049 : 822049 ∈ P := S2 822049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 822049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 822049 g822049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68648) h  -- d = 68648: 11 | 27733793+1, 43+1
    rw [show (2:ℕ) ^ 68648 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27733793 : 27733793 ∈ P := S2 27733793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27733793 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 27733793 g27733793 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68776) h  -- d = 68776: 17 | 2751041+1, 67+1
    rw [show (2:ℕ) ^ 68776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2751041 : 2751041 ∈ P := S2 2751041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2751041 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2751041 g2751041 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68792) h  -- d = 68792: 17 | 12382561+1, 67+1
    rw [show (2:ℕ) ^ 68792 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 87 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12382561 : 12382561 ∈ P := S2 12382561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12382561 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12382561 g12382561 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68872) h  -- d = 68872: 5 | 275489+1, 109+1
    rw [show (2:ℕ) ^ 68872 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g275489 : 275489 ∈ P := S2 275489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275489 (by norm_num))
    have g18457697 : 18457697 ∈ P := S2 18457697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18457697 (by norm_num))
    have g653 : 653 ∈ P := S1 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 18457697 g18457697 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 653 g653 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 275489 g275489 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 68984) h  -- d = 68984: 5^2 | 76649+1
    rw [show (2:ℕ) ^ 68984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 88 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1379681 : 1379681 ∈ P := S2 1379681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1379681 (by norm_num))
    have g76649 : 76649 ∈ P := S1 76649 (by norm_num) (by norm_num) (hnz (by norm_num)) 1379681 g1379681 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 76649 g76649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69128) h  -- d = 69128: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 69128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 89 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g10507457 : 10507457 ∈ P := S2 10507457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10507457 (by norm_num))
    have g5857 : 5857 ∈ P := S1 5857 (by norm_num) (by norm_num) (hnz (by norm_num)) 10507457 g10507457 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5857 g5857 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69304) h  -- d = 69304: 17 | 67+1, 15401+1
    rw [show (2:ℕ) ^ 69304 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 90 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g277217 : 277217 ∈ P := S2 277217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277217 (by norm_num))
    have g15401 : 15401 ∈ P := S1 15401 (by norm_num) (by norm_num) (hnz (by norm_num)) 277217 g277217 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 15401 g15401 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69512) h  -- d = 69512: 5 | 3058529+1, 79+1
    rw [show (2:ℕ) ^ 69512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 91 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3058529 : 3058529 ∈ P := S2 3058529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3058529 (by norm_num))
    have g1390241 : 1390241 ∈ P := S2 1390241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1390241 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1390241 g1390241 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3058529 g3058529 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 69656) h  -- d = 69656: 11 | 4179361+1, 43+1
    rw [show (2:ℕ) ^ 69656 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 92 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4179361 : 4179361 ∈ P := S2 4179361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4179361 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4179361 g4179361 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70264) h  -- d = 70264: 7^2 | 10399073+1
    rw [show (2:ℕ) ^ 70264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 95 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10399073 : 10399073 ∈ P := S2 10399073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399073 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399073 g10399073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70568) h  -- d = 70568: 17 | 67+1, 101+1
    rw [show (2:ℕ) ^ 70568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 96 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 96 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12419969 : 12419969 ∈ P := S2 12419969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12419969 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 12419969 g12419969 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70808) h  -- d = 70808: 53 | 211+1, 4027+1
    rw [show (2:ℕ) ^ 70808 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1699393 : 1699393 ∈ P := S2 1699393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1699393 (by norm_num))
    have g211 : 211 ∈ P := S1 211 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699393 g1699393 (by norm_num)
    have g4027 : 4027 ∈ P := S1 4027 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699393 g1699393 (by norm_num)
    exact absurd (S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 211 g211 4027 g4027 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70888) h  -- d = 70888: 5 | 59+1, 89+1
    rw [show (2:ℕ) ^ 70888 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g283553 : 283553 ∈ P := S2 283553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 283553 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 283553 g283553 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 283553 g283553 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 70936) h  -- d = 70936: 17 | 67+1, 14551+1
    rw [show (2:ℕ) ^ 70936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 98 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1134977 : 1134977 ∈ P := S2 1134977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1134977 (by norm_num))
    have g14551 : 14551 ∈ P := S1 14551 (by norm_num) (by norm_num) (hnz (by norm_num)) 1134977 g1134977 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 14551 g14551 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71432) h  -- d = 71432: 5 | 1714369+1, 19+1
    rw [show (2:ℕ) ^ 71432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1714369 : 1714369 ∈ P := S2 1714369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1714369 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1714369 g1714369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1714369 g1714369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71464) h  -- d = 71464: 5^2 | 260999+1
    rw [show (2:ℕ) ^ 71464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 101 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12005953 : 12005953 ∈ P := S2 12005953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12005953 (by norm_num))
    have g260999 : 260999 ∈ P := S1 260999 (by norm_num) (by norm_num) (hnz (by norm_num)) 12005953 g12005953 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 260999 g260999 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71608) h  -- d = 71608: 11 | 859297+1, 43+1
    rw [show (2:ℕ) ^ 71608 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g859297 : 859297 ∈ P := S2 859297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 859297 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 859297 g859297 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 71752) h  -- d = 71752: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 71752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 102 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g24395681 : 24395681 ∈ P := S2 24395681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24395681 (by norm_num))
    have g4065947 : 4065947 ∈ P := S1 4065947 (by norm_num) (by norm_num) (hnz (by norm_num)) 24395681 g24395681 (by norm_num)
    have g2131 : 2131 ∈ P := S1 2131 (by norm_num) (by norm_num) (hnz (by norm_num)) 4065947 g4065947 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056, 74264, 74344, 74968, 75016, 75176, 75352, 75496, 75736, 75832, 75976, 76408} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72104) h  -- d = 72104: 67 | 3^11+1, 528763+1
    rw [show (2:ℕ) ^ 72104 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3172577 : 3172577 ∈ P := S2 3172577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3172577 (by norm_num))
    have g528763 : 528763 ∈ P := S1 528763 (by norm_num) (by norm_num) (hnz (by norm_num)) 3172577 g3172577 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 528763 g528763 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72136) h  -- d = 72136: 17^2 | 1733+1
    rw [show (2:ℕ) ^ 72136 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 104 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1154177 : 1154177 ∈ P := S2 1154177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1154177 (by norm_num))
    have g1733 : 1733 ∈ P := S1 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) 1154177 g1154177 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72232) h  -- d = 72232: 29^2 | 24558881+1
    rw [show (2:ℕ) ^ 72232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24558881 : 24558881 ∈ P := S2 24558881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24558881 (by norm_num))
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 24558881 g24558881 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72344) h  -- d = 72344: 7 | 23439457+1, 10597+1
    rw [show (2:ℕ) ^ 72344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23439457 : 23439457 ∈ P := S2 23439457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23439457 (by norm_num))
    have g21193 : 21193 ∈ P := S1 21193 (by norm_num) (by norm_num) (hnz (by norm_num)) 23439457 g23439457 (by norm_num)
    have g10597 : 10597 ∈ P := S1 10597 (by norm_num) (by norm_num) (hnz (by norm_num)) 21193 g21193 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 23439457 g23439457 10597 g10597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72392) h  -- d = 72392: 17 | 36485569+1, 67+1
    rw [show (2:ℕ) ^ 72392 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 105 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36485569 : 36485569 ∈ P := S2 36485569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36485569 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 36485569 g36485569 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 72872) h  -- d = 72872: 5 | 19+1, 239+1
    rw [show (2:ℕ) ^ 72872 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12242497 : 12242497 ∈ P := S2 12242497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12242497 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12242497 g12242497 (by norm_num)
    have g322171 : 322171 ∈ P := S1 322171 (by norm_num) (by norm_num) (hnz (by norm_num)) 12242497 g12242497 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 322171 g322171 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73016) h  -- d = 73016: 11 | 876193+1, 43+1
    rw [show (2:ℕ) ^ 73016 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g876193 : 876193 ∈ P := S2 876193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 876193 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 876193 g876193 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73064) h  -- d = 73064: 43 | 257+1, 876769+1
    rw [show (2:ℕ) ^ 73064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g876769 : 876769 ∈ P := S2 876769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 876769 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 876769 g876769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73096) h  -- d = 73096: 7 | 11695361+1, 83+1
    rw [show (2:ℕ) ^ 73096 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 109 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11695361 : 11695361 ∈ P := S2 11695361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11695361 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11695361 g11695361 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73592) h  -- d = 73592: 5 | 1766209+1, 239+1
    rw [show (2:ℕ) ^ 73592 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 111 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1766209 : 1766209 ∈ P := S2 1766209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1766209 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766209 g1766209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766209 g1766209 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73768) h  -- d = 73768: 7 | 13+1, 1191637+1
    rw [show (2:ℕ) ^ 73768 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 112 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30982561 : 30982561 ∈ P := S2 30982561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30982561 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 30982561 g30982561 (by norm_num)
    have g1191637 : 1191637 ∈ P := S1 1191637 (by norm_num) (by norm_num) (hnz (by norm_num)) 30982561 g30982561 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1191637 g1191637 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73816) h  -- d = 73816: 7 | 885793+1, 13+1
    rw [show (2:ℕ) ^ 73816 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g885793 : 885793 ∈ P := S2 885793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 885793 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 885793 g885793 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 885793 g885793 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 73928) h  -- d = 73928: 7 | 13+1, 13901+1
    rw [show (2:ℕ) ^ 73928 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 113 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3252833 : 3252833 ∈ P := S2 3252833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3252833 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3252833 g3252833 (by norm_num)
    have g13901 : 13901 ∈ P := S1 13901 (by norm_num) (by norm_num) (hnz (by norm_num)) 3252833 g3252833 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 13901 g13901 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74056) h  -- d = 74056: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 74056 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 114 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g3554689 : 3554689 ∈ P := S2 3554689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3554689 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 3554689 g3554689 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74264) h  -- d = 74264: 5^2 | 24655649+1
    rw [show (2:ℕ) ^ 74264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24655649 : 24655649 ∈ P := S2 24655649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24655649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24655649 g24655649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74344) h  -- d = 74344: 17 | 67+1, 5507+1
    rw [show (2:ℕ) ^ 74344 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 115 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g297377 : 297377 ∈ P := S2 297377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 297377 (by norm_num))
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 297377 g297377 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 74968) h  -- d = 74968: 11 | 9296033+1, 43+1
    rw [show (2:ℕ) ^ 74968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 118 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9296033 : 9296033 ∈ P := S2 9296033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9296033 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9296033 g9296033 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75016) h  -- d = 75016: 7 | 13+1, 2393+1
    rw [show (2:ℕ) ^ 75016 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23705057 : 23705057 ∈ P := S2 23705057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23705057 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 23705057 g23705057 (by norm_num)
    have g2393 : 2393 ∈ P := S1 2393 (by norm_num) (by norm_num) (hnz (by norm_num)) 23705057 g23705057 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2393 g2393 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75176) h  -- d = 75176: 5^2 | 149+1
    rw [show (2:ℕ) ^ 75176 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 119 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8119009 : 8119009 ∈ P := S2 8119009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8119009 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 8119009 g8119009 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75352) h  -- d = 75352: 17 | 301409+1, 67+1
    rw [show (2:ℕ) ^ 75352 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 120 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g301409 : 301409 ∈ P := S2 301409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301409 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 301409 g301409 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75496) h  -- d = 75496: 17 | 67+1, 3523147+1
    rw [show (2:ℕ) ^ 75496 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 121 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g21138881 : 21138881 ∈ P := S2 21138881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21138881 (by norm_num))
    have g3523147 : 3523147 ∈ P := S1 3523147 (by norm_num) (by norm_num) (hnz (by norm_num)) 21138881 g21138881 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 3523147 g3523147 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75736) h  -- d = 75736: 13^2 | 1013+1
    rw [show (2:ℕ) ^ 75736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 122 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3938273 : 3938273 ∈ P := S2 3938273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3938273 (by norm_num))
    have g72931 : 72931 ∈ P := S1 72931 (by norm_num) (by norm_num) (hnz (by norm_num)) 3938273 g3938273 (by norm_num)
    have g18233 : 18233 ∈ P := S1 18233 (by norm_num) (by norm_num) (hnz (by norm_num)) 72931 g72931 (by norm_num)
    have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 18233 g18233 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75832) h  -- d = 75832: 5 | 6369889+1, 439+1
    rw [show (2:ℕ) ^ 75832 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6369889 : 6369889 ∈ P := S2 6369889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6369889 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 6369889 g6369889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6369889 g6369889 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 75976) h  -- d = 75976: 67 | 3^11+1, 42209+1
    rw [show (2:ℕ) ^ 75976 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 123 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3039041 : 3039041 ∈ P := S2 3039041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3039041 (by norm_num))
    have g506507 : 506507 ∈ P := S1 506507 (by norm_num) (by norm_num) (hnz (by norm_num)) 3039041 g3039041 (by norm_num)
    have g42209 : 42209 ∈ P := S1 42209 (by norm_num) (by norm_num) (hnz (by norm_num)) 506507 g506507 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 42209 g42209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76408) h  -- d = 76408: 7 | 305633+1, 83+1
    rw [show (2:ℕ) ^ 76408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 126 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g305633 : 305633 ∈ P := S2 305633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305633 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 305633 g305633 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({76696, 76744, 76984, 77432, 77512, 77752, 77912, 78296, 78536, 79208, 79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76696) h  -- d = 76696: 17 | 67+1, 5813+1
    rw [show (2:ℕ) ^ 76696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g15032417 : 15032417 ∈ P := S2 15032417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15032417 (by norm_num))
    have g5813 : 5813 ∈ P := S1 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) 15032417 g15032417 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5813 g5813 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76744) h  -- d = 76744: 11 | 3990689+1, 43+1
    rw [show (2:ℕ) ^ 76744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 127 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3990689 : 3990689 ∈ P := S2 3990689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3990689 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3990689 g3990689 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 76984) h  -- d = 76984: 17 | 67+1, 82483+1
    rw [show (2:ℕ) ^ 76984 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 128 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9238081 : 9238081 ∈ P := S2 9238081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9238081 (by norm_num))
    have g659863 : 659863 ∈ P := S1 659863 (by norm_num) (by norm_num) (hnz (by norm_num)) 9238081 g9238081 (by norm_num)
    have g82483 : 82483 ∈ P := S1 82483 (by norm_num) (by norm_num) (hnz (by norm_num)) 659863 g659863 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 82483 g82483 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77432) h  -- d = 77432: 11 | 2787553+1, 36857633+1
    rw [show (2:ℕ) ^ 77432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2787553 : 2787553 ∈ P := S2 2787553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2787553 (by norm_num))
    have g36857633 : 36857633 ∈ P := S2 36857633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36857633 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2787553 g2787553 36857633 g36857633 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77512) h  -- d = 77512: 5^2 | 310049+1
    rw [show (2:ℕ) ^ 77512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 131 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g310049 : 310049 ∈ P := S2 310049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 310049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 310049 g310049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77752) h  -- d = 77752: 5^2 | 1866049+1
    rw [show (2:ℕ) ^ 77752 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 132 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1866049 : 1866049 ∈ P := S2 1866049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1866049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1866049 g1866049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 77912) h  -- d = 77912: 5^2 | 31476449+1
    rw [show (2:ℕ) ^ 77912 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 133 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31476449 : 31476449 ∈ P := S2 31476449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31476449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 31476449 g31476449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78296) h  -- d = 78296: 5 | 19+1, 229+1
    rw [show (2:ℕ) ^ 78296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 135 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7203233 : 7203233 ∈ P := S2 7203233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7203233 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 7203233 g7203233 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g457 : 457 ∈ P := S1 457 (by norm_num) (by norm_num) (hnz (by norm_num)) 7203233 g7203233 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 457 g457 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 78536) h  -- d = 78536: 5 | 628289+1, 179+1
    rw [show (2:ℕ) ^ 78536 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 136 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 136 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g628289 : 628289 ∈ P := S2 628289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628289 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 628289 g628289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 628289 g628289 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79208) h  -- d = 79208: 7 | 20663+1, 41+1
    rw [show (2:ℕ) ^ 79208 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 140 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g950497 : 950497 ∈ P := S2 950497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 950497 (by norm_num))
    have g20663 : 20663 ∈ P := S1 20663 (by norm_num) (by norm_num) (hnz (by norm_num)) 950497 g950497 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 20663 g20663 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20663 g20663 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 79432) h  -- d = 79432: 5^2 | 5083649+1
    rw [show (2:ℕ) ^ 79432 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 141 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5083649 : 5083649 ∈ P := S2 5083649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5083649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5083649 g5083649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80264) h  -- d = 80264: 11 | 642113+1, 43+1
    rw [show (2:ℕ) ^ 80264 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 145 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g642113 : 642113 ∈ P := S2 642113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 642113 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 642113 g642113 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80488) h  -- d = 80488: 43 | 257+1, 25112257+1
    rw [show (2:ℕ) ^ 80488 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 146 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g25112257 : 25112257 ∈ P := S2 25112257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25112257 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 25112257 g25112257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80632) h  -- d = 80632: 7 | 21609377+1, 41+1
    rw [show (2:ℕ) ^ 80632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 147 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21609377 : 21609377 ∈ P := S2 21609377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21609377 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 21609377 g21609377 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 21609377 g21609377 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80824) h  -- d = 80824: 5 | 969889+1, 96989+1
    rw [show (2:ℕ) ^ 80824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g969889 : 969889 ∈ P := S2 969889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 969889 (by norm_num))
    have g96989 : 96989 ∈ P := S1 96989 (by norm_num) (by norm_num) (hnz (by norm_num)) 969889 g969889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 969889 g969889 96989 g96989 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 80888) h  -- d = 80888: 5 | 5338609+1, 29+1
    rw [show (2:ℕ) ^ 80888 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 148 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10677217 : 10677217 ∈ P := S2 10677217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10677217 (by norm_num))
    have g5338609 : 5338609 ∈ P := S1 5338609 (by norm_num) (by norm_num) (hnz (by norm_num)) 10677217 g10677217 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5338609 g5338609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5338609 g5338609 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81112) h  -- d = 81112: 5^2 | 324449+1
    rw [show (2:ℕ) ^ 81112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g324449 : 324449 ∈ P := S2 324449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 324449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 324449 g324449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81128) h  -- d = 81128: 7 | 48677+1, 83+1
    rw [show (2:ℕ) ^ 81128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 149 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g973537 : 973537 ∈ P := S2 973537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 973537 (by norm_num))
    have g486769 : 486769 ∈ P := S1 486769 (by norm_num) (by norm_num) (hnz (by norm_num)) 973537 g973537 (by norm_num)
    have g48677 : 48677 ∈ P := S1 48677 (by norm_num) (by norm_num) (hnz (by norm_num)) 486769 g486769 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48677 g48677 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81304) h  -- d = 81304: 67 | 3^11+1, 325217+1
    rw [show (2:ℕ) ^ 81304 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 150 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 150 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g325217 : 325217 ∈ P := S2 325217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325217 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 325217 g325217 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 81688) h  -- d = 81688: 5^2 | 149+1
    rw [show (2:ℕ) ^ 81688 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 88 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 152 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19605121 : 19605121 ∈ P := S2 19605121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19605121 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 19605121 g19605121 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82024) h  -- d = 82024: 5 | 5309+1, 59+1
    rw [show (2:ℕ) ^ 82024 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3280961 : 3280961 ∈ P := S2 3280961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3280961 (by norm_num))
    have g5309 : 5309 ∈ P := S1 5309 (by norm_num) (by norm_num) (hnz (by norm_num)) 3280961 g3280961 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82136) h  -- d = 82136: 7^2 | 657089+1
    rw [show (2:ℕ) ^ 82136 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g657089 : 657089 ∈ P := S2 657089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 657089 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 657089 g657089 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82184) h  -- d = 82184: 5 | 179+1, 19+1
    rw [show (2:ℕ) ^ 82184 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 154 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11505761 : 11505761 ∈ P := S2 11505761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11505761 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 11505761 g11505761 (by norm_num)
    have g3571 : 3571 ∈ P := S1 3571 (by norm_num) (by norm_num) (hnz (by norm_num)) 11505761 g11505761 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3571 g3571 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82424) h  -- d = 82424: 7 | 3626657+1, 83+1
    rw [show (2:ℕ) ^ 82424 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3626657 : 3626657 ∈ P := S2 3626657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3626657 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3626657 g3626657 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82504) h  -- d = 82504: 5 | 19+1, 260539+1
    rw [show (2:ℕ) ^ 82504 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 104 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 156 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9900481 : 9900481 ∈ P := S2 9900481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9900481 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9900481 g9900481 (by norm_num)
    have g260539 : 260539 ∈ P := S1 260539 (by norm_num) (by norm_num) (hnz (by norm_num)) 9900481 g9900481 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 260539 g260539 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776, 85048, 85208, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88216, 88552, 88696, 88936, 89192, 89944} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82664) h  -- d = 82664: 5 | 7605089+1, 229+1
    rw [show (2:ℕ) ^ 82664 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7605089 : 7605089 ∈ P := S2 7605089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7605089 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 7605089 g7605089 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7605089 g7605089 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 82696) h  -- d = 82696: 7 | 9923521+1, 251+1
    rw [show (2:ℕ) ^ 82696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 157 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9923521 : 9923521 ∈ P := S2 9923521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9923521 (by norm_num))
    have g708823 : 708823 ∈ P := S1 708823 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923521 g9923521 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 708823 g708823 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 9923521 g9923521 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83128) h  -- d = 83128: 7^2 | 332513+1
    rw [show (2:ℕ) ^ 83128 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 159 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g332513 : 332513 ∈ P := S2 332513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 332513 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 332513 g332513 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83464) h  -- d = 83464: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 83464 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 161 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 161 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1001569 : 1001569 ∈ P := S2 1001569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1001569 (by norm_num))
    have g2131 : 2131 ∈ P := S1 2131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1001569 g1001569 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83624) h  -- d = 83624: 7 | 4013953+1, 35839+1
    rw [show (2:ℕ) ^ 83624 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4013953 : 4013953 ∈ P := S2 4013953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4013953 (by norm_num))
    have g286711 : 286711 ∈ P := S1 286711 (by norm_num) (by norm_num) (hnz (by norm_num)) 4013953 g4013953 (by norm_num)
    have g35839 : 35839 ∈ P := S1 35839 (by norm_num) (by norm_num) (hnz (by norm_num)) 286711 g286711 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4013953 g4013953 35839 g35839 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 83672) h  -- d = 83672: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 83672 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 162 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19077217 : 19077217 ∈ P := S2 19077217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19077217 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 19077217 g19077217 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 19077217 g19077217 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84232) h  -- d = 84232: 11 | 336929+1, 43+1
    rw [show (2:ℕ) ^ 84232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g336929 : 336929 ∈ P := S2 336929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 336929 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 336929 g336929 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84328) h  -- d = 84328: 17 | 337313+1, 67+1
    rw [show (2:ℕ) ^ 84328 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 128 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 165 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g337313 : 337313 ∈ P := S2 337313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 337313 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 337313 g337313 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84712) h  -- d = 84712: 17 | 8471201+1, 67+1
    rw [show (2:ℕ) ^ 84712 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8471201 : 8471201 ∈ P := S2 8471201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8471201 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8471201 g8471201 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 84776) h  -- d = 84776: 13^2 | 5086561+1
    rw [show (2:ℕ) ^ 84776 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 167 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5086561 : 5086561 ∈ P := S2 5086561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5086561 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5086561 g5086561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85048) h  -- d = 85048: 11^2 | 50093+1
    rw [show (2:ℕ) ^ 85048 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 169 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30957473 : 30957473 ∈ P := S2 30957473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30957473 (by norm_num))
    have g50093 : 50093 ∈ P := S1 50093 (by norm_num) (by norm_num) (hnz (by norm_num)) 30957473 g30957473 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 50093 g50093 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 85208) h  -- d = 85208: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 85208 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 170 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 170 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1704161 : 1704161 ∈ P := S2 1704161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1704161 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 1704161 g1704161 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 86824) h  -- d = 86824: 43 | 257+1, 1041889+1
    rw [show (2:ℕ) ^ 86824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 178 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1041889 : 1041889 ∈ P := S2 1041889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1041889 (by norm_num))
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 1041889 g1041889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87064) h  -- d = 87064: 5 | 266029+1, 719+1
    rw [show (2:ℕ) ^ 87064 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 64 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19154081 : 19154081 ∈ P := S2 19154081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19154081 (by norm_num))
    have g3192347 : 3192347 ∈ P := S1 3192347 (by norm_num) (by norm_num) (hnz (by norm_num)) 19154081 g19154081 (by norm_num)
    have g266029 : 266029 ∈ P := S1 266029 (by norm_num) (by norm_num) (hnz (by norm_num)) 3192347 g3192347 (by norm_num)
    have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 266029 g266029 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 266029 g266029 719 g719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87112) h  -- d = 87112: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 87112 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 179 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29618081 : 29618081 ∈ P := S2 29618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29618081 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 29618081 g29618081 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87272) h  -- d = 87272: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 87272 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 180 * 2 ^ 72 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 180 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12218081 : 12218081 ∈ P := S2 12218081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12218081 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 12218081 g12218081 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87496) h  -- d = 87496: 17 | 1049953+1, 67+1
    rw [show (2:ℕ) ^ 87496 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1049953 : 1049953 ∈ P := S2 1049953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1049953 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1049953 g1049953 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87512) h  -- d = 87512: 11 | 43+1, 373+1
    rw [show (2:ℕ) ^ 87512 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 181 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g21002881 : 21002881 ∈ P := S2 21002881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21002881 (by norm_num))
    have g10501441 : 10501441 ∈ P := S1 10501441 (by norm_num) (by norm_num) (hnz (by norm_num)) 21002881 g21002881 (by norm_num)
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 10501441 g10501441 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 87848) h  -- d = 87848: 11 | 26003009+1, 43+1
    rw [show (2:ℕ) ^ 87848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 183 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26003009 : 26003009 ∈ P := S2 26003009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26003009 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 26003009 g26003009 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88216) h  -- d = 88216: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 88216 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 16 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 185 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3528641 : 3528641 ∈ P := S2 3528641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3528641 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528641 g3528641 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88552) h  -- d = 88552: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 88552 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 186 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g354209 : 354209 ∈ P := S2 354209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 354209 (by norm_num))
    have g11807 : 11807 ∈ P := S1 11807 (by norm_num) (by norm_num) (hnz (by norm_num)) 354209 g354209 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 11807 g11807 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88696) h  -- d = 88696: 7^2 | 1419137+1
    rw [show (2:ℕ) ^ 88696 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 187 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 187 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1419137 : 1419137 ∈ P := S2 1419137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1419137 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1419137 g1419137 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 88936) h  -- d = 88936: 7 | 3557441+1, 83+1
    rw [show (2:ℕ) ^ 88936 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 188 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3557441 : 3557441 ∈ P := S2 3557441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3557441 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3557441 g3557441 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89192) h  -- d = 89192: 5^2 | 3924449+1
    rw [show (2:ℕ) ^ 89192 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 189 * 2 ^ 192 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 189 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3924449 : 3924449 ∈ P := S2 3924449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3924449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3924449 g3924449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 89944) h  -- d = 89944: 17 | 1079329+1, 67+1
    rw [show (2:ℕ) ^ 89944 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 193 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1079329 : 1079329 ∈ P := S2 1079329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1079329 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1079329 g1079329 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90184) h  -- d = 90184: 7^2 | 97+1
    rw [show (2:ℕ) ^ 90184 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 194 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1082209 : 1082209 ∈ P := S2 1082209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1082209 (by norm_num))
    have g3491 : 3491 ∈ P := S1 3491 (by norm_num) (by norm_num) (hnz (by norm_num)) 1082209 g1082209 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 3491 g3491 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90824) h  -- d = 90824: 67 | 3^11+1, 2179777+1
    rw [show (2:ℕ) ^ 90824 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 24 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2179777 : 2179777 ∈ P := S2 2179777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2179777 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 2179777 g2179777 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90952) h  -- d = 90952: 67 | 3^11+1, 363809+1
    rw [show (2:ℕ) ^ 90952 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g363809 : 363809 ∈ P := S2 363809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363809 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 363809 g363809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 90968) h  -- d = 90968: 43 | 257+1, 859+1
    rw [show (2:ℕ) ^ 90968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 198 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g1819361 : 1819361 ∈ P := S2 1819361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1819361 (by norm_num))
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 1819361 g1819361 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 859 g859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91384) h  -- d = 91384: 19^2 | 16814657+1
    rw [show (2:ℕ) ^ 91384 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 184 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 200 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16814657 : 16814657 ∈ P := S2 16814657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16814657 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 16814657 g16814657 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91736) h  -- d = 91736: 7^2 | 1100833+1
    rw [show (2:ℕ) ^ 91736 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 202 * 2 ^ 136 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 202 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1100833 : 1100833 ∈ P := S2 1100833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1100833 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1100833 g1100833 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91912) h  -- d = 91912: 5^2 | 367649+1
    rw [show (2:ℕ) ^ 91912 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 112 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 112 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g367649 : 367649 ∈ P := S2 367649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 367649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 367649 g367649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 91976) h  -- d = 91976: 257 | 2^91976+1, 11037121+1
    rw [show (2:ℕ) ^ 91976 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 176 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 203 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11037121 : 11037121 ∈ P := S2 11037121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11037121 (by norm_num))
    exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 11037121 g11037121 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92152) h  -- d = 92152: 11 | 368609+1, 43+1
    rw [show (2:ℕ) ^ 92152 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 152 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 204 * 2 ^ 152 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g368609 : 368609 ∈ P := S2 368609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 368609 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 368609 g368609 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92296) h  -- d = 92296: 11 | 43+1, 79111+1
    rw [show (2:ℕ) ^ 92296 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 96 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 205 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1107553 : 1107553 ∈ P := S2 1107553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1107553 (by norm_num))
    have g79111 : 79111 ∈ P := S1 79111 (by norm_num) (by norm_num) (hnz (by norm_num)) 1107553 g1107553 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 79111 g79111 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92408) h  -- d = 92408: 5^2 | 5174849+1
    rw [show (2:ℕ) ^ 92408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 206 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5174849 : 5174849 ∈ P := S2 5174849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5174849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5174849 g5174849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92632) h  -- d = 92632: 5 | 370529+1, 179+1
    rw [show (2:ℕ) ^ 92632 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370529 : 370529 ∈ P := S2 370529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370529 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 370529 g370529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 370529 g370529 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92744) h  -- d = 92744: 19^2 | 680123+1
    rw [show (2:ℕ) ^ 92744 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 144 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 207 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4080737 : 4080737 ∈ P := S2 4080737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4080737 (by norm_num))
    have g680123 : 680123 ∈ P := S1 680123 (by norm_num) (by norm_num) (hnz (by norm_num)) 4080737 g4080737 (by norm_num)
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 680123 g680123 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 92968) h  -- d = 92968: 5 | 1487489+1, 179+1
    rw [show (2:ℕ) ^ 92968 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 208 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1487489 : 1487489 ∈ P := S2 1487489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1487489 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 1487489 g1487489 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1487489 g1487489 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93256) h  -- d = 93256: 11 | 43+1, 62171+1
    rw [show (2:ℕ) ^ 93256 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 56 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 210 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g1492097 : 1492097 ∈ P := S2 1492097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1492097 (by norm_num))
    have g248683 : 248683 ∈ P := S1 248683 (by norm_num) (by norm_num) (hnz (by norm_num)) 1492097 g1492097 (by norm_num)
    have g62171 : 62171 ∈ P := S1 62171 (by norm_num) (by norm_num) (hnz (by norm_num)) 248683 g248683 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 62171 g62171 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93448) h  -- d = 93448: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 93448 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 211 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 211 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g5980673 : 5980673 ∈ P := S2 5980673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5980673 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 5980673 g5980673 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 93848) h  -- d = 93848: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 93848 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 213 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12387937 : 12387937 ∈ P := S2 12387937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12387937 (by norm_num))
    have g3793 : 3793 ∈ P := S1 3793 (by norm_num) (by norm_num) (hnz (by norm_num)) 12387937 g12387937 (by norm_num)
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 3793 g3793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94168) h  -- d = 94168: 7^2 | 28627073+1
    rw [show (2:ℕ) ^ 94168 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 214 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28627073 : 28627073 ∈ P := S2 28627073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28627073 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28627073 g28627073 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94232) h  -- d = 94232: 43^2 | 26008033+1
    rw [show (2:ℕ) ^ 94232 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 32 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 215 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26008033 : 26008033 ∈ P := S2 26008033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26008033 (by norm_num))
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 26008033 g26008033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94408) h  -- d = 94408: 5^2 | 1049+1
    rw [show (2:ℕ) ^ 94408 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 8 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g377633 : 377633 ∈ P := S2 377633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 377633 (by norm_num))
    have g62939 : 62939 ∈ P := S1 62939 (by norm_num) (by norm_num) (hnz (by norm_num)) 377633 g377633 (by norm_num)
    have g1049 : 1049 ∈ P := S1 1049 (by norm_num) (by norm_num) (hnz (by norm_num)) 62939 g62939 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1049 g1049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94568) h  -- d = 94568: 11 | 1891361+1, 43+1
    rw [show (2:ℕ) ^ 94568 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 168 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 216 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1891361 : 1891361 ∈ P := S2 1891361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1891361 (by norm_num))
    have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1891361 g1891361 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 94648) h  -- d = 94648: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 94648 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 48 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 217 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g378593 : 378593 ∈ P := S2 378593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 378593 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 378593 g378593 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem hd896dbc_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ (({42088, 42184, 42472, 42632, 42664, 42808, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624} : Finset ℕ) ∪
      ({47896, 48584, 48632, 49208, 49768, 49928, 49976, 50296, 50488, 50536, 50632, 50936, 50984, 51032, 51112, 51448, 51752, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528} : Finset ℕ) ∪
      ({53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928, 56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664} : Finset ℕ) ∪
      ({58936, 59288, 60296, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984, 63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368} : Finset ℕ) ∪
      ({65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304, 69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752} : Finset ℕ) ∪
      ({72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056, 74264, 74344, 74968, 75016, 75176, 75352, 75496, 75736, 75832, 75976, 76408} : Finset ℕ) ∪
      ({76696, 76744, 76984, 77432, 77512, 77752, 77912, 78296, 78536, 79208, 79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504} : Finset ℕ) ∪
      ({82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776, 85048, 85208, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88216, 88552, 88696, 88936, 89192, 89944} : Finset ℕ) ∪
      ({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact hd896dbc_c0 hP h3P E d h
  · exact hd896dbc_c1 hP h3P E d h
  · exact hd896dbc_c2 hP h3P E d h
  · exact hd896dbc_c3 hP h3P E d h
  · exact hd896dbc_c4 hP h3P E d h
  · exact hd896dbc_c5 hP h3P E d h
  · exact hd896dbc_c6 hP h3P E d h
  · exact hd896dbc_c7 hP h3P E d h
  · exact hd896dbc_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 => ?_⟩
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
  have t1 := hd896dbc_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({5261, 5273, 5309, 5329, 5333, 5351, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5987, 6073, 6079, 6151, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389} ∪
      {6431, 6469, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057, 7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7577, 7583} ∪
      {7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597, 8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861} ∪
      {8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9371, 9377, 9397, 9419, 9437, 9467, 9479, 9497, 9551, 9587, 9593, 9623, 9679, 9689, 9719, 9739, 9787, 9817, 9901} ∪
      {9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597, 10631, 10651, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11027, 11069, 11087, 11117, 11149, 11243} ∪
      {11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831} : Finset ℕ),
      8 * k ∈ (({42088, 42184, 42472, 42632, 42664, 42808, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624} : Finset ℕ) ∪
      ({47896, 48584, 48632, 49208, 49768, 49928, 49976, 50296, 50488, 50536, 50632, 50936, 50984, 51032, 51112, 51448, 51752, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528} : Finset ℕ) ∪
      ({53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928, 56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664} : Finset ℕ) ∪
      ({58936, 59288, 60296, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984, 63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368} : Finset ℕ) ∪
      ({65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304, 69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752} : Finset ℕ) ∪
      ({72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056, 74264, 74344, 74968, 75016, 75176, 75352, 75496, 75736, 75832, 75976, 76408} : Finset ℕ) ∪
      ({76696, 76744, 76984, 77432, 77512, 77752, 77912, 78296, 78536, 79208, 79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504} : Finset ℕ) ∪
      ({82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776, 85048, 85208, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88216, 88552, 88696, 88936, 89192, 89944} : Finset ℕ) ∪
      ({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({5261, 5273, 5309, 5329, 5333, 5351, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5987, 6073, 6079, 6151, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373, 6379, 6389} ∪
      {6431, 6469, 6473, 6481, 6557, 6569, 6607, 6653, 6689, 6691, 6701, 6733, 6761, 6791, 6793, 6823, 6829, 6833, 6841, 6869, 6871, 6883, 6911, 6971, 6991, 7001, 7013, 7019, 7043, 7057, 7069, 7121, 7177, 7321, 7333, 7367, 7411, 7537, 7577, 7583} ∪
      {7589, 7607, 7639, 7717, 7789, 7793, 7823, 7841, 7873, 7883, 7949, 7951, 7963, 8003, 8009, 8011, 8039, 8093, 8123, 8171, 8219, 8269, 8291, 8429, 8461, 8543, 8563, 8581, 8597, 8599, 8609, 8623, 8641, 8663, 8689, 8707, 8783, 8821, 8851, 8861} ∪
      {8867, 8929, 8933, 8951, 8969, 9013, 9017, 9029, 9043, 9049, 9109, 9127, 9133, 9137, 9199, 9221, 9227, 9241, 9257, 9283, 9293, 9371, 9377, 9397, 9419, 9437, 9467, 9479, 9497, 9551, 9587, 9593, 9623, 9679, 9689, 9719, 9739, 9787, 9817, 9901} ∪
      {9929, 10033, 10061, 10079, 10103, 10111, 10139, 10141, 10163, 10211, 10253, 10267, 10273, 10303, 10313, 10333, 10337, 10391, 10433, 10453, 10459, 10529, 10541, 10589, 10597, 10631, 10651, 10853, 10883, 10889, 10909, 10937, 10939, 10981, 11027, 11069, 11087, 11117, 11149, 11243} ∪
      {11273, 11353, 11369, 11371, 11423, 11467, 11489, 11497, 11519, 11537, 11551, 11579, 11593, 11621, 11657, 11681, 11731, 11771, 11779, 11801, 11821, 11831} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (8 * k) = 16 * k by ring] at this
  by_cases hc : padicValNat 2 n % 944 = 472
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1
