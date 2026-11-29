import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13, a = padicValNat 2 n is odd, a >= 262, 23 or 31 divides n, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 409 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^13 + 1) prod (p + 1) = 2^(a+1) 3^13 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   s232_sieve: a is no odd multiple of any of 231 new values d = 1 mod 2, 3407 <= d <= 6673,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^13 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (167), a prime dividing both 2^d+1 and some p+1 (6), a square dividing some p+1 (58).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 818 = 409.   H2 (OPEN): a mod 818 <> 409.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 3389), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (mo1_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 818 = 409.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 = 409 →
    (∀ k ∈ ({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947} ∪
      {3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441} ∪
      {4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971} ∪
      {5011, 5039, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585} ∪
      {5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} ∪
      {6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569, 6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    (23∣n ∨ 31∣n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 818 <> 409.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    (∀ k ∈ ({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947} ∪
      {3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441} ∪
      {4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971} ∪
      {5011, 5039, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585} ∪
      {5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} ∪
      {6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569, 6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    (23∣n ∨ 31∣n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem s232_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3407) h  -- d = 3407: 5 | 7815659+1, 19+1
    rw [show (2:ℕ) ^ 3407 = (2 ^ 200) ^ 17 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7815659 : 7815659 ∈ P := S2 7815659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7815659 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7815659 g7815659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3413) h  -- d = 3413: 19 | 398581+1, 569+1
    rw [show (2:ℕ) ^ 3413 = (2 ^ 200) ^ 17 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6827 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3437) h  -- d = 3437: 11 | 43+1, 89363+1
    rw [show (2:ℕ) ^ 3437 = (2 ^ 200) ^ 17 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g89363 : 89363 ∈ P := S2 89363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89363 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 89363 g89363 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3449) h  -- d = 3449: 5^2 | 6899+1
    rw [show (2:ℕ) ^ 3449 = (2 ^ 200) ^ 17 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3457) h  -- d = 3457: 5 | 439+1, 19+1
    rw [show (2:ℕ) ^ 3457 = (2 ^ 200) ^ 17 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55313 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3489) h  -- d = 3489: 7^2 | 307033+1
    rw [show (2:ℕ) ^ 3489 = (2 ^ 200) ^ 17 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g307033 : 307033 ∈ P := S2 307033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 307033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307033 g307033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3491) h  -- d = 3491: 7^2 | 97+1
    rw [show (2:ℕ) ^ 3491 = (2 ^ 200) ^ 17 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20947 : 20947 ∈ P := S2 20947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20947 (by norm_num))
    have g5237 : 5237 ∈ P := S1 5237 (by norm_num) (by norm_num) (hnz (by norm_num)) 20947 g20947 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 5237 g5237 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3505) h  -- d = 3505: 11 | 2^3505+1, 1717451+1
    rw [show (2:ℕ) ^ 3505 = (2 ^ 200) ^ 17 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 105 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1717451 : 1717451 ∈ P := S2 1717451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1717451 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 1717451 g1717451 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3511) h  -- d = 3511: 17 | 1537819+1, 398581+1
    rw [show (2:ℕ) ^ 3511 = (2 ^ 200) ^ 17 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1537819 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3521) h  -- d = 3521: 7^2 | 587+1
    rw [show (2:ℕ) ^ 3521 = (2 ^ 200) ^ 17 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7043 : 7043 ∈ P := S2 7043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7043 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 7043 g7043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3533) h  -- d = 3533: 17 | 398581+1, 42397+1
    rw [show (2:ℕ) ^ 3533 = (2 ^ 200) ^ 17 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84793 (by norm_num))
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 42397 g42397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3545) h  -- d = 3545: 11 | 2^3545+1, 263+1
    rw [show (2:ℕ) ^ 3545 = (2 ^ 200) ^ 17 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 263 g263 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3547) h  -- d = 3547: 17 | 21283+1, 398581+1
    rw [show (2:ℕ) ^ 3547 = (2 ^ 200) ^ 17 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21283 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3581) h  -- d = 3581: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 3581 = (2 ^ 200) ^ 17 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23462713 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3583) h  -- d = 3583: 5^2 | 21499+1
    rw [show (2:ℕ) ^ 3583 = (2 ^ 200) ^ 17 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21499 : 21499 ∈ P := S2 21499 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21499 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21499 g21499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3593) h  -- d = 3593: 5^2 | 599+1
    rw [show (2:ℕ) ^ 3593 = (2 ^ 200) ^ 17 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7187 : 7187 ∈ P := S2 7187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7187 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 7187 g7187 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3631) h  -- d = 3631: 7 | 13+1, 419+1
    rw [show (2:ℕ) ^ 3631 = (2 ^ 200) ^ 18 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21787 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3643) h  -- d = 3643: 5 | 19+1, 21859+1
    rw [show (2:ℕ) ^ 3643 = (2 ^ 200) ^ 18 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87433 (by norm_num))
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 21859 g21859 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3647) h  -- d = 3647: 11 | 43+1, 501203+1
    rw [show (2:ℕ) ^ 3647 = (2 ^ 200) ^ 18 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 501203 g501203 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3659) h  -- d = 3659: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 3659 = (2 ^ 200) ^ 18 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3183331 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3665) h  -- d = 3665: 13 | 7331+1, 103+1
    rw [show (2:ℕ) ^ 3665 = (2 ^ 200) ^ 18 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 65 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7331 : 7331 ∈ P := S2 7331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7331 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7331 g7331 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3671) h  -- d = 3671: 17 | 398581+1, 5507+1
    rw [show (2:ℕ) ^ 3671 = (2 ^ 200) ^ 18 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g22027 : 22027 ∈ P := S2 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22027 (by norm_num))
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3673) h  -- d = 3673: 19 | 440761+1, 398581+1
    rw [show (2:ℕ) ^ 3673 = (2 ^ 200) ^ 18 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440761 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3691) h  -- d = 3691: 7^2 | 22147+1
    rw [show (2:ℕ) ^ 3691 = (2 ^ 200) ^ 18 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22147 : 22147 ∈ P := S2 22147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22147 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22147 g22147 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3709) h  -- d = 3709: 7^2 | 3538387+1
    rw [show (2:ℕ) ^ 3709 = (2 ^ 200) ^ 18 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3538387 : 3538387 ∈ P := S2 3538387 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3538387 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3538387 g3538387 (by norm_num)

theorem s232_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3727) h  -- d = 3727: 5 | 797579+1, 19+1
    rw [show (2:ℕ) ^ 3727 = (2 ^ 200) ^ 18 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797579 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3761) h  -- d = 3761: 17 | 30089+1, 398581+1
    rw [show (2:ℕ) ^ 3761 = (2 ^ 200) ^ 18 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30089 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3769) h  -- d = 3769: 5^2 | 349+1
    rw [show (2:ℕ) ^ 3769 = (2 ^ 200) ^ 18 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37691 : 37691 ∈ P := S2 37691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37691 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 37691 g37691 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3803) h  -- d = 3803: 5^2 | 16794049+1
    rw [show (2:ℕ) ^ 3803 = (2 ^ 200) ^ 19 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16794049 : 16794049 ∈ P := S2 16794049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16794049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16794049 g16794049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3821) h  -- d = 3821: 7^2 | 7643+1
    rw [show (2:ℕ) ^ 3821 = (2 ^ 200) ^ 19 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7643 : 7643 ∈ P := S2 7643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7643 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7643 g7643 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3863) h  -- d = 3863: 5 | 25055419+1, 29+1
    rw [show (2:ℕ) ^ 3863 = (2 ^ 200) ^ 19 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25055419 : 25055419 ∈ P := S2 25055419 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25055419 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25055419 g25055419 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3877) h  -- d = 3877: 5 | 22308259+1, 239+1
    rw [show (2:ℕ) ^ 3877 = (2 ^ 200) ^ 19 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22308259 : 22308259 ∈ P := S2 22308259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22308259 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22308259 g22308259 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3881) h  -- d = 3881: 5^2 | 499+1
    rw [show (2:ℕ) ^ 3881 = (2 ^ 200) ^ 19 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69859 : 69859 ∈ P := S2 69859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69859 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 69859 g69859 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3903) h  -- d = 3903: 5^2 | 35970049+1
    rw [show (2:ℕ) ^ 3903 = (2 ^ 200) ^ 19 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35970049 : 35970049 ∈ P := S2 35970049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35970049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35970049 g35970049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3917) h  -- d = 3917: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 3917 = (2 ^ 200) ^ 19 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1741 g1741 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3919) h  -- d = 3919: 5 | 30967939+1, 29+1
    rw [show (2:ℕ) ^ 3919 = (2 ^ 200) ^ 19 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3923) h  -- d = 3923: 13 | 467+1, 103+1
    rw [show (2:ℕ) ^ 3923 = (2 ^ 200) ^ 19 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (by norm_num))
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3929) h  -- d = 3929: 5 | 2640289+1, 264029+1
    rw [show (2:ℕ) ^ 3929 = (2 ^ 200) ^ 19 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640289 (by norm_num))
    have g264029 : 264029 ∈ P := S1 264029 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 264029 g264029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3941) h  -- d = 3941: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 3941 = (2 ^ 200) ^ 19 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g7883 : 7883 ∈ P := S2 7883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7883 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 7883 g7883 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3947) h  -- d = 3947: 11 | 307+1, 131+1
    rw [show (2:ℕ) ^ 3947 = (2 ^ 200) ^ 19 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55259 : 55259 ∈ P := S2 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55259 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 (by norm_num)
    have g1641953 : 1641953 ∈ P := S2 1641953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641953 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641953 g1641953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3963) h  -- d = 3963: 7 | 307+1, 13+1
    rw [show (2:ℕ) ^ 3963 = (2 ^ 200) ^ 19 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87187 : 87187 ∈ P := S2 87187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87187 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 87187 g87187 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3967) h  -- d = 3967: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 3967 = (2 ^ 200) ^ 19 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g277691 : 277691 ∈ P := S2 277691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277691 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 277691 g277691 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3989) h  -- d = 3989: 17 | 295187+1, 398581+1
    rw [show (2:ℕ) ^ 3989 = (2 ^ 200) ^ 19 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g295187 : 295187 ∈ P := S2 295187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295187 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 295187 g295187 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4001) h  -- d = 4001: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4001 = (2 ^ 200) ^ 20 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32009 : 32009 ∈ P := S2 32009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32009 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 32009 g32009 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4007) h  -- d = 4007: 5 | 8751289+1, 875129+1
    rw [show (2:ℕ) ^ 4007 = (2 ^ 200) ^ 20 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8751289 : 8751289 ∈ P := S2 8751289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8751289 (by norm_num))
    have g875129 : 875129 ∈ P := S1 875129 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8751289 g8751289 875129 g875129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4013) h  -- d = 4013: 19 | 2094787+1, 398581+1
    rw [show (2:ℕ) ^ 4013 = (2 ^ 200) ^ 20 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2094787 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4019) h  -- d = 4019: 5 | 59+1, 19+1
    rw [show (2:ℕ) ^ 4019 = (2 ^ 200) ^ 20 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1286081 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4027) h  -- d = 4027: 7^2 | 2673929+1
    rw [show (2:ℕ) ^ 4027 = (2 ^ 200) ^ 20 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2673929 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4049) h  -- d = 4049: 7 | 72883+1, 3984217+1
    rw [show (2:ℕ) ^ 4049 = (2 ^ 200) ^ 20 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72883 : 72883 ∈ P := S2 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72883 (by norm_num))
    have g3984217 : 3984217 ∈ P := S2 3984217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3984217 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 3984217 g3984217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4051) h  -- d = 4051: 7 | 89123+1, 13+1
    rw [show (2:ℕ) ^ 4051 = (2 ^ 200) ^ 20 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89123 : 89123 ∈ P := S2 89123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89123 (by norm_num))
    have g64817 : 64817 ∈ P := S2 64817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64817 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 64817 g64817 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 89123 g89123 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4073) h  -- d = 4073: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4073 = (2 ^ 200) ^ 20 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8147 : 8147 ∈ P := S2 8147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8147 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 8147 g8147 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4079) h  -- d = 4079: 47^2 | 16373107+1
    rw [show (2:ℕ) ^ 4079 = (2 ^ 200) ^ 20 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16373107 : 16373107 ∈ P := S2 16373107 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16373107 (by norm_num))
    exact S6 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 16373107 g16373107 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4099) h  -- d = 4099: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 4099 = (2 ^ 200) ^ 20 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2164273 (by norm_num))
    have g154591 : 154591 ∈ P := S1 154591 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 (by norm_num)
    have g4831 : 4831 ∈ P := S1 4831 (by norm_num) (by norm_num) (hnz (by norm_num)) 154591 g154591 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4831 g4831 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4111) h  -- d = 4111: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 4111 = (2 ^ 200) ^ 20 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1274411 : 1274411 ∈ P := S2 1274411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1274411 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 1274411 g1274411 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1741 g1741 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4139) h  -- d = 4139: 11 | 57947+1, 439+1
    rw [show (2:ℕ) ^ 4139 = (2 ^ 200) ^ 20 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57947 : 57947 ∈ P := S2 57947 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57947 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 57947 g57947 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4143) h  -- d = 4143: 5^2 | 563449+1
    rw [show (2:ℕ) ^ 4143 = (2 ^ 200) ^ 20 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1126897 : 1126897 ∈ P := S2 1126897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1126897 (by norm_num))
    have g563449 : 563449 ∈ P := S1 563449 (by norm_num) (by norm_num) (hnz (by norm_num)) 1126897 g1126897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 563449 g563449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4145) h  -- d = 4145: 11 | 2^4145+1, 307+1
    rw [show (2:ℕ) ^ 4145 = (2 ^ 200) ^ 20 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174091 : 174091 ∈ P := S2 174091 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174091 (by norm_num))
    have g613 : 613 ∈ P := S1 613 (by norm_num) (by norm_num) (hnz (by norm_num)) 174091 g174091 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 613 g613 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 307 g307 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4151) h  -- d = 4151: 11 | 43+1, 1187+1
    rw [show (2:ℕ) ^ 4151 = (2 ^ 200) ^ 20 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g1187 : 1187 ∈ P := S2 1187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1187 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 1187 g1187 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4157) h  -- d = 4157: 5 | 21549889+1, 7669+1
    rw [show (2:ℕ) ^ 4157 = (2 ^ 200) ^ 20 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21549889 : 21549889 ∈ P := S2 21549889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21549889 (by norm_num))
    have g7669 : 7669 ∈ P := S1 7669 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21549889 g21549889 7669 g7669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4177) h  -- d = 4177: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4177 = (2 ^ 200) ^ 20 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 177 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27234041 : 27234041 ∈ P := S2 27234041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27234041 (by norm_num))
    have g412637 : 412637 ∈ P := S1 412637 (by norm_num) (by norm_num) (hnz (by norm_num)) 27234041 g27234041 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 412637 g412637 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4193) h  -- d = 4193: 13^2 | 310283+1
    rw [show (2:ℕ) ^ 4193 = (2 ^ 200) ^ 20 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g310283 : 310283 ∈ P := S2 310283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 310283 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 310283 g310283 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4195) h  -- d = 4195: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 4195 = (2 ^ 200) ^ 20 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 195 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25171 : 25171 ∈ P := S2 25171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25171 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25171 g25171 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4201) h  -- d = 4201: 17 | 67217+1, 398581+1
    rw [show (2:ℕ) ^ 4201 = (2 ^ 200) ^ 21 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67217 : 67217 ∈ P := S2 67217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67217 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67217 g67217 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4229) h  -- d = 4229: 13 | 19031+1, 103+1
    rw [show (2:ℕ) ^ 4229 = (2 ^ 200) ^ 21 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g76123 : 76123 ∈ P := S2 76123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76123 (by norm_num))
    have g19031 : 19031 ∈ P := S1 19031 (by norm_num) (by norm_num) (hnz (by norm_num)) 76123 g76123 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19031 g19031 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4259) h  -- d = 4259: 19 | 398581+1, 51109+1
    rw [show (2:ℕ) ^ 4259 = (2 ^ 200) ^ 21 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102217 (by norm_num))
    have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 51109 g51109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4269) h  -- d = 4269: 5 | 8539+1, 19+1
    rw [show (2:ℕ) ^ 4269 = (2 ^ 200) ^ 21 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8539 : 8539 ∈ P := S2 8539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8539 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8539 g8539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4271) h  -- d = 4271: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 4271 = (2 ^ 200) ^ 21 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g538147 : 538147 ∈ P := S2 538147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 538147 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 538147 g538147 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4273) h  -- d = 4273: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 4273 = (2 ^ 200) ^ 21 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g4922497 : 4922497 ∈ P := S2 4922497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4922497 (by norm_num))
    have g7481 : 7481 ∈ P := S1 7481 (by norm_num) (by norm_num) (hnz (by norm_num)) 4922497 g4922497 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 7481 g7481 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4285) h  -- d = 4285: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 4285 = (2 ^ 200) ^ 21 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g899851 : 899851 ∈ P := S2 899851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 899851 (by norm_num))
    have g9781 : 9781 ∈ P := S1 9781 (by norm_num) (by norm_num) (hnz (by norm_num)) 899851 g899851 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 9781 g9781 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4287) h  -- d = 4287: 5 | 179+1, 479+1
    rw [show (2:ℕ) ^ 4287 = (2 ^ 200) ^ 21 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171481 : 171481 ∈ P := S2 171481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171481 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 171481 g171481 (by norm_num)
    have g479 : 479 ∈ P := S1 479 (by norm_num) (by norm_num) (hnz (by norm_num)) 171481 g171481 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 479 g479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4327) h  -- d = 4327: 7 | 173081+1, 13+1
    rw [show (2:ℕ) ^ 4327 = (2 ^ 200) ^ 21 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173081 : 173081 ∈ P := S2 173081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173081 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 173081 g173081 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4341) h  -- d = 4341: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 4341 = (2 ^ 200) ^ 21 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g43411 : 43411 ∈ P := S2 43411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43411 (by norm_num))
    have g10853 : 10853 ∈ P := S1 10853 (by norm_num) (by norm_num) (hnz (by norm_num)) 43411 g43411 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 10853 g10853 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4349) h  -- d = 4349: 5^2 | 8699+1
    rw [show (2:ℕ) ^ 4349 = (2 ^ 200) ^ 21 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4357) h  -- d = 4357: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 4357 = (2 ^ 200) ^ 21 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g174281 : 174281 ∈ P := S2 174281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174281 (by norm_num))
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 174281 g174281 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 937 g937 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4373) h  -- d = 4373: 5 | 163259+1, 19+1
    rw [show (2:ℕ) ^ 4373 = (2 ^ 200) ^ 21 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g979553 : 979553 ∈ P := S2 979553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 979553 (by norm_num))
    have g163259 : 163259 ∈ P := S1 163259 (by norm_num) (by norm_num) (hnz (by norm_num)) 979553 g979553 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4391) h  -- d = 4391: 5^2 | 499+1
    rw [show (2:ℕ) ^ 4391 = (2 ^ 200) ^ 21 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g131731 : 131731 ∈ P := S2 131731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131731 (by norm_num))
    have g32933 : 32933 ∈ P := S1 32933 (by norm_num) (by norm_num) (hnz (by norm_num)) 131731 g131731 (by norm_num)
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 32933 g32933 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4409) h  -- d = 4409: 7^2 | 8819+1
    rw [show (2:ℕ) ^ 4409 = (2 ^ 200) ^ 22 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8819 : 8819 ∈ P := S2 8819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8819 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8819 g8819 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4413) h  -- d = 4413: 5 | 12603529+1, 11779+1
    rw [show (2:ℕ) ^ 4413 = (2 ^ 200) ^ 22 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12603529 : 12603529 ∈ P := S2 12603529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12603529 (by norm_num))
    have g11779 : 11779 ∈ P := S1 11779 (by norm_num) (by norm_num) (hnz (by norm_num)) 12603529 g12603529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12603529 g12603529 11779 g11779 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4421) h  -- d = 4421: 5 | 79579+1, 19+1
    rw [show (2:ℕ) ^ 4421 = (2 ^ 200) ^ 22 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79579 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4441) h  -- d = 4441: 5 | 79939+1, 19+1
    rw [show (2:ℕ) ^ 4441 = (2 ^ 200) ^ 22 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79939 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4451) h  -- d = 4451: 13 | 4094921+1, 1117+1
    rw [show (2:ℕ) ^ 4451 = (2 ^ 200) ^ 22 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4094921 : 4094921 ∈ P := S2 4094921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4094921 (by norm_num))
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4094921 g4094921 1117 g1117 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4463) h  -- d = 4463: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4463 = (2 ^ 200) ^ 22 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g856897 : 856897 ∈ P := S2 856897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 856897 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 856897 g856897 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4467) h  -- d = 4467: 7 | 178681+1, 3191+1
    rw [show (2:ℕ) ^ 4467 = (2 ^ 200) ^ 22 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g178681 : 178681 ∈ P := S2 178681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178681 (by norm_num))
    have g12763 : 12763 ∈ P := S1 12763 (by norm_num) (by norm_num) (hnz (by norm_num)) 178681 g178681 (by norm_num)
    have g3191 : 3191 ∈ P := S1 3191 (by norm_num) (by norm_num) (hnz (by norm_num)) 12763 g12763 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 178681 g178681 3191 g3191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4481) h  -- d = 4481: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 4481 = (2 ^ 200) ^ 22 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8963 : 8963 ∈ P := S2 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8963 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4483) h  -- d = 4483: 5^2 | 2716699+1
    rw [show (2:ℕ) ^ 4483 = (2 ^ 200) ^ 22 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2716699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4493) h  -- d = 4493: 5 | 1069+1, 19+1
    rw [show (2:ℕ) ^ 4493 = (2 ^ 200) ^ 22 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5400587 : 5400587 ∈ P := S2 5400587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5400587 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 5400587 g5400587 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4501) h  -- d = 4501: 5^2 | 2916649+1
    rw [show (2:ℕ) ^ 4501 = (2 ^ 200) ^ 22 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2916649 : 2916649 ∈ P := S2 2916649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2916649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2916649 g2916649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4513) h  -- d = 4513: 19 | 153443+1, 398581+1
    rw [show (2:ℕ) ^ 4513 = (2 ^ 200) ^ 22 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153443 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4517) h  -- d = 4517: 19 | 36137+1, 398581+1
    rw [show (2:ℕ) ^ 4517 = (2 ^ 200) ^ 22 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36137 : 36137 ∈ P := S2 36137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36137 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 36137 g36137 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4547) h  -- d = 4547: 19 | 27283+1, 398581+1
    rw [show (2:ℕ) ^ 4547 = (2 ^ 200) ^ 22 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27283 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4561) h  -- d = 4561: 5 | 29+1, 359+1
    rw [show (2:ℕ) ^ 4561 = (2 ^ 200) ^ 22 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957811 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4603) h  -- d = 4603: 5 | 859+1, 19+1
    rw [show (2:ℕ) ^ 4603 = (2 ^ 200) ^ 23 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5109331 : 5109331 ∈ P := S2 5109331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5109331 (by norm_num))
    have g859 : 859 ∈ P := S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 5109331 g5109331 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 859 g859 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4639) h  -- d = 4639: 5 | 24229+1, 19+1
    rw [show (2:ℕ) ^ 4639 = (2 ^ 200) ^ 23 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8044027 (by norm_num))
    have g24229 : 24229 ∈ P := S1 24229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24229 g24229 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4643) h  -- d = 4643: 7 | 5417+1, 13+1
    rw [show (2:ℕ) ^ 4643 = (2 ^ 200) ^ 23 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65003 (by norm_num))
    have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4647) h  -- d = 4647: 7 | 6971+1, 83+1
    rw [show (2:ℕ) ^ 4647 = (2 ^ 200) ^ 23 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27883 : 27883 ∈ P := S2 27883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27883 (by norm_num))
    have g6971 : 6971 ∈ P := S1 6971 (by norm_num) (by norm_num) (hnz (by norm_num)) 27883 g27883 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4657) h  -- d = 4657: 5^2 | 298049+1
    rw [show (2:ℕ) ^ 4657 = (2 ^ 200) ^ 23 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4659) h  -- d = 4659: 5 | 19+1, 9319+1
    rw [show (2:ℕ) ^ 4659 = (2 ^ 200) ^ 23 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g37273 : 37273 ∈ P := S2 37273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37273 (by norm_num))
    have g18637 : 18637 ∈ P := S1 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) 37273 g37273 (by norm_num)
    have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 9319 g9319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4663) h  -- d = 4663: 5 | 74609+1, 829+1
    rw [show (2:ℕ) ^ 4663 = (2 ^ 200) ^ 23 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74609 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4673) h  -- d = 4673: 19 | 398581+1, 3343+1
    rw [show (2:ℕ) ^ 4673 = (2 ^ 200) ^ 23 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g869179 : 869179 ∈ P := S2 869179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869179 (by norm_num))
    have g3343 : 3343 ∈ P := S1 3343 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3343 g3343 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4679) h  -- d = 4679: 5^2 | 56149+1
    rw [show (2:ℕ) ^ 4679 = (2 ^ 200) ^ 23 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g112297 : 112297 ∈ P := S2 112297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112297 (by norm_num))
    have g56149 : 56149 ∈ P := S1 56149 (by norm_num) (by norm_num) (hnz (by norm_num)) 112297 g112297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56149 g56149 (by norm_num)

theorem s232_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 5011, 5039, 5081, 5091, 5113} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4703) h  -- d = 4703: 17 | 28219+1, 398581+1
    rw [show (2:ℕ) ^ 4703 = (2 ^ 200) ^ 23 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28219 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4723) h  -- d = 4723: 7^2 | 170029+1
    rw [show (2:ℕ) ^ 4723 = (2 ^ 200) ^ 23 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340057 : 340057 ∈ P := S2 340057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340057 (by norm_num))
    have g170029 : 170029 ∈ P := S1 170029 (by norm_num) (by norm_num) (hnz (by norm_num)) 340057 g340057 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 170029 g170029 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4729) h  -- d = 4729: 11^2 | 113497+1
    rw [show (2:ℕ) ^ 4729 = (2 ^ 200) ^ 23 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g113497 : 113497 ∈ P := S2 113497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113497 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 113497 g113497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4749) h  -- d = 4749: 11^2 | 37993+1
    rw [show (2:ℕ) ^ 4749 = (2 ^ 200) ^ 23 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37993 : 37993 ∈ P := S2 37993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37993 g37993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4783) h  -- d = 4783: 19 | 398581+1, 37+1
    rw [show (2:ℕ) ^ 4783 = (2 ^ 200) ^ 23 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105227 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4791) h  -- d = 4791: 103 | 823+1, 617+1
    rw [show (2:ℕ) ^ 4791 = (2 ^ 200) ^ 23 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g268297 : 268297 ∈ P := S2 268297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268297 (by norm_num))
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 268297 g268297 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 617 g617 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4793) h  -- d = 4793: 17 | 9587+1, 398581+1
    rw [show (2:ℕ) ^ 4793 = (2 ^ 200) ^ 23 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9587 : 9587 ∈ P := S2 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9587 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9587 g9587 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4801) h  -- d = 4801: 17 | 2237267+1, 398581+1
    rw [show (2:ℕ) ^ 4801 = (2 ^ 200) ^ 24 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2237267 : 2237267 ∈ P := S2 2237267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2237267 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2237267 g2237267 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4813) h  -- d = 4813: 7 | 48131+1, 13+1
    rw [show (2:ℕ) ^ 4813 = (2 ^ 200) ^ 24 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48131 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4817) h  -- d = 4817: 7^2 | 125243+1
    rw [show (2:ℕ) ^ 4817 = (2 ^ 200) ^ 24 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125243 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4821) h  -- d = 4821: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 4821 = (2 ^ 200) ^ 24 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g9643 : 9643 ∈ P := S2 9643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9643 (by norm_num))
    have g2411 : 2411 ∈ P := S1 2411 (by norm_num) (by norm_num) (hnz (by norm_num)) 9643 g9643 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 2411 g2411 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4877) h  -- d = 4877: 17 | 17332859+1, 398581+1
    rw [show (2:ℕ) ^ 4877 = (2 ^ 200) ^ 24 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17332859 : 17332859 ∈ P := S2 17332859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17332859 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17332859 g17332859 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4889) h  -- d = 4889: 7 | 41+1, 13+1
    rw [show (2:ℕ) ^ 4889 = (2 ^ 200) ^ 24 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39113 : 39113 ∈ P := S2 39113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39113 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 39113 g39113 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4919) h  -- d = 4919: 17 | 304979+1, 398581+1
    rw [show (2:ℕ) ^ 4919 = (2 ^ 200) ^ 24 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g304979 : 304979 ∈ P := S2 304979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304979 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 304979 g304979 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4933) h  -- d = 4933: 13 | 404507+1, 103+1
    rw [show (2:ℕ) ^ 4933 = (2 ^ 200) ^ 24 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404507 : 404507 ∈ P := S2 404507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404507 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 404507 g404507 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4943) h  -- d = 4943: 5^2 | 206399+1
    rw [show (2:ℕ) ^ 4943 = (2 ^ 200) ^ 24 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35500627 : 35500627 ∈ P := S2 35500627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35500627 (by norm_num))
    have g206399 : 206399 ∈ P := S1 206399 (by norm_num) (by norm_num) (hnz (by norm_num)) 35500627 g35500627 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 206399 g206399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4951) h  -- d = 4951: 5 | 22418129+1, 19+1
    rw [show (2:ℕ) ^ 4951 = (2 ^ 200) ^ 24 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22418129 : 22418129 ∈ P := S2 22418129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22418129 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 22418129 g22418129 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4957) h  -- d = 4957: 7 | 198281+1, 13+1
    rw [show (2:ℕ) ^ 4957 = (2 ^ 200) ^ 24 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g198281 : 198281 ∈ P := S2 198281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 198281 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 198281 g198281 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4963) h  -- d = 4963: 11 | 43+1, 263+1
    rw [show (2:ℕ) ^ 4963 = (2 ^ 200) ^ 24 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 263 g263 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4971) h  -- d = 4971: 7^2 | 97+1
    rw [show (2:ℕ) ^ 4971 = (2 ^ 200) ^ 24 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39769 : 39769 ∈ P := S2 39769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39769 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 39769 g39769 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5011) h  -- d = 5011: 19 | 230507+1, 398581+1
    rw [show (2:ℕ) ^ 5011 = (2 ^ 200) ^ 25 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 11 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g230507 : 230507 ∈ P := S2 230507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230507 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 230507 g230507 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5039) h  -- d = 5039: 19 | 398581+1, 126311+1
    rw [show (2:ℕ) ^ 5039 = (2 ^ 200) ^ 25 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3789329 : 3789329 ∈ P := S2 3789329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3789329 (by norm_num))
    have g126311 : 126311 ∈ P := S1 126311 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 126311 g126311 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5081) h  -- d = 5081: 11^2 | 10163+1
    rw [show (2:ℕ) ^ 5081 = (2 ^ 200) ^ 25 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10163 : 10163 ∈ P := S2 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10163 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10163 g10163 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5091) h  -- d = 5091: 11 | 1249841+1, 946417+1
    rw [show (2:ℕ) ^ 5091 = (2 ^ 200) ^ 25 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 91 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4999363 : 4999363 ∈ P := S2 4999363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4999363 (by norm_num))
    have g1249841 : 1249841 ∈ P := S1 1249841 (by norm_num) (by norm_num) (hnz (by norm_num)) 4999363 g4999363 (by norm_num)
    have g18928339 : 18928339 ∈ P := S2 18928339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18928339 (by norm_num))
    have g946417 : 946417 ∈ P := S1 946417 (by norm_num) (by norm_num) (hnz (by norm_num)) 18928339 g18928339 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1249841 g1249841 946417 g946417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5113) h  -- d = 5113: 7 | 10399843+1, 13+1
    rw [show (2:ℕ) ^ 5113 = (2 ^ 200) ^ 25 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10399843 : 10399843 ∈ P := S2 10399843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10399843 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10399843 g10399843 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5147) h  -- d = 5147: 13 | 6863+1, 103+1
    rw [show (2:ℕ) ^ 5147 = (2 ^ 200) ^ 25 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41177 : 41177 ∈ P := S2 41177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41177 (by norm_num))
    have g6863 : 6863 ∈ P := S1 6863 (by norm_num) (by norm_num) (hnz (by norm_num)) 41177 g41177 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6863 g6863 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5165) h  -- d = 5165: 7 | 10331+1, 41+1
    rw [show (2:ℕ) ^ 5165 = (2 ^ 200) ^ 25 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10331 : 10331 ∈ P := S2 10331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10331 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331 g10331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331 g10331 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5167) h  -- d = 5167: 7 | 433+1, 13+1
    rw [show (2:ℕ) ^ 5167 = (2 ^ 200) ^ 25 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g651043 : 651043 ∈ P := S2 651043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 651043 (by norm_num))
    have g3463 : 3463 ∈ P := S1 3463 (by norm_num) (by norm_num) (hnz (by norm_num)) 651043 g651043 (by norm_num)
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 3463 g3463 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 433 g433 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5169) h  -- d = 5169: 7 | 6533617+1, 13+1
    rw [show (2:ℕ) ^ 5169 = (2 ^ 200) ^ 25 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6533617 : 6533617 ∈ P := S2 6533617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6533617 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6533617 g6533617 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6533617 g6533617 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5189) h  -- d = 5189: 17 | 398581+1, 7207+1
    rw [show (2:ℕ) ^ 5189 = (2 ^ 200) ^ 25 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g259451 : 259451 ∈ P := S2 259451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259451 (by norm_num))
    have g7207 : 7207 ∈ P := S1 7207 (by norm_num) (by norm_num) (hnz (by norm_num)) 259451 g259451 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 7207 g7207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5197) h  -- d = 5197: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5197 = (2 ^ 200) ^ 25 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2213923 : 2213923 ∈ P := S2 2213923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2213923 (by norm_num))
    have g553481 : 553481 ∈ P := S1 553481 (by norm_num) (by norm_num) (hnz (by norm_num)) 2213923 g2213923 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 553481 g553481 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5209) h  -- d = 5209: 5 | 929+1, 19+1
    rw [show (2:ℕ) ^ 5209 = (2 ^ 200) ^ 26 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9970027 : 9970027 ∈ P := S2 9970027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9970027 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 9970027 g9970027 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 929 g929 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5259) h  -- d = 5259: 5 | 19+1, 1069+1
    rw [show (2:ℕ) ^ 5259 = (2 ^ 200) ^ 26 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g410203 : 410203 ∈ P := S2 410203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 410203 (by norm_num))
    have g102551 : 102551 ∈ P := S1 102551 (by norm_num) (by norm_num) (hnz (by norm_num)) 410203 g410203 (by norm_num)
    have g4273 : 4273 ∈ P := S1 4273 (by norm_num) (by norm_num) (hnz (by norm_num)) 102551 g102551 (by norm_num)
    have g2137 : 2137 ∈ P := S1 2137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4273 g4273 (by norm_num)
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137 g2137 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5279) h  -- d = 5279: 7 | 950221+1, 13+1
    rw [show (2:ℕ) ^ 5279 = (2 ^ 200) ^ 26 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1900441 : 1900441 ∈ P := S2 1900441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1900441 (by norm_num))
    have g950221 : 950221 ∈ P := S1 950221 (by norm_num) (by norm_num) (hnz (by norm_num)) 1900441 g1900441 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5303) h  -- d = 5303: 5 | 19739+1, 19+1
    rw [show (2:ℕ) ^ 5303 = (2 ^ 200) ^ 26 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710603 : 710603 ∈ P := S2 710603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710603 (by norm_num))
    have g19739 : 19739 ∈ P := S1 19739 (by norm_num) (by norm_num) (hnz (by norm_num)) 710603 g710603 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19739 g19739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5305) h  -- d = 5305: 11 | 2^5305+1, 4421+1
    rw [show (2:ℕ) ^ 5305 = (2 ^ 200) ^ 26 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 105 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53051 : 53051 ∈ P := S2 53051 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53051 (by norm_num))
    have g4421 : 4421 ∈ P := S1 4421 (by norm_num) (by norm_num) (hnz (by norm_num)) 53051 g53051 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 4421 g4421 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5309) h  -- d = 5309: 5 | 7079+1, 1669+1
    rw [show (2:ℕ) ^ 5309 = (2 ^ 200) ^ 26 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 109 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42473 : 42473 ∈ P := S2 42473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42473 (by norm_num))
    have g7079 : 7079 ∈ P := S1 7079 (by norm_num) (by norm_num) (hnz (by norm_num)) 42473 g42473 (by norm_num)
    have g1114891 : 1114891 ∈ P := S2 1114891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1114891 (by norm_num))
    have g1669 : 1669 ∈ P := S1 1669 (by norm_num) (by norm_num) (hnz (by norm_num)) 1114891 g1114891 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7079 g7079 1669 g1669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5331) h  -- d = 5331: 5 | 5160409+1, 19+1
    rw [show (2:ℕ) ^ 5331 = (2 ^ 200) ^ 26 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5160409 : 5160409 ∈ P := S2 5160409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5160409 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5160409 g5160409 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5333) h  -- d = 5333: 7 | 10667+1, 13+1
    rw [show (2:ℕ) ^ 5333 = (2 ^ 200) ^ 26 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10667 : 10667 ∈ P := S2 10667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10667 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10667 g10667 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5345) h  -- d = 5345: 11 | 2^5345+1, 10691+1
    rw [show (2:ℕ) ^ 5345 = (2 ^ 200) ^ 26 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10691 : 10691 ∈ P := S2 10691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10691 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 10691 g10691 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5349) h  -- d = 5349: 103 | 617+1, 823+1
    rw [show (2:ℕ) ^ 5349 = (2 ^ 200) ^ 26 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g42793 : 42793 ∈ P := S2 42793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42793 (by norm_num))
    have g21397 : 21397 ∈ P := S1 21397 (by norm_num) (by norm_num) (hnz (by norm_num)) 42793 g42793 (by norm_num)
    have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 21397 g21397 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 823 g823 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5361) h  -- d = 5361: 7 | 10723+1, 13+1
    rw [show (2:ℕ) ^ 5361 = (2 ^ 200) ^ 26 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10723 : 10723 ∈ P := S2 10723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10723 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10723 g10723 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5381) h  -- d = 5381: 5^2 | 43049+1
    rw [show (2:ℕ) ^ 5381 = (2 ^ 200) ^ 26 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43049 : 43049 ∈ P := S2 43049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43049 g43049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5387) h  -- d = 5387: 5 | 8048179+1, 19+1
    rw [show (2:ℕ) ^ 5387 = (2 ^ 200) ^ 26 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8048179 : 8048179 ∈ P := S2 8048179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8048179 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8048179 g8048179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5393) h  -- d = 5393: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 5393 = (2 ^ 200) ^ 26 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5738153 : 5738153 ∈ P := S2 5738153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5738153 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5738153 g5738153 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5399) h  -- d = 5399: 17 | 398581+1, 40493+1
    rw [show (2:ℕ) ^ 5399 = (2 ^ 200) ^ 26 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g161971 : 161971 ∈ P := S2 161971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 161971 (by norm_num))
    have g40493 : 40493 ∈ P := S1 40493 (by norm_num) (by norm_num) (hnz (by norm_num)) 161971 g161971 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 40493 g40493 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5407) h  -- d = 5407: 5 | 439+1, 739+1
    rw [show (2:ℕ) ^ 5407 = (2 ^ 200) ^ 27 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g648841 : 648841 ∈ P := S2 648841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648841 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 739 g739 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5433) h  -- d = 5433: 19 | 10867+1, 398581+1
    rw [show (2:ℕ) ^ 5433 = (2 ^ 200) ^ 27 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10867 : 10867 ∈ P := S2 10867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10867 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10867 g10867 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5441) h  -- d = 5441: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 5441 = (2 ^ 200) ^ 27 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7182121 : 7182121 ∈ P := S2 7182121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7182121 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 7182121 g7182121 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5455) h  -- d = 5455: 17 | 654601+1, 398581+1
    rw [show (2:ℕ) ^ 5455 = (2 ^ 200) ^ 27 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g654601 : 654601 ∈ P := S2 654601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 654601 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 654601 g654601 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5493) h  -- d = 5493: 5^2 | 6514699+1
    rw [show (2:ℕ) ^ 5493 = (2 ^ 200) ^ 27 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6514699 : 6514699 ∈ P := S2 6514699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6514699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6514699 g6514699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5501) h  -- d = 5501: 7 | 11003+1, 13+1
    rw [show (2:ℕ) ^ 5501 = (2 ^ 200) ^ 27 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11003 : 11003 ∈ P := S2 11003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11003 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11003 g11003 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5507) h  -- d = 5507: 5 | 4427629+1, 19+1
    rw [show (2:ℕ) ^ 5507 = (2 ^ 200) ^ 27 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8855257 : 8855257 ∈ P := S2 8855257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8855257 (by norm_num))
    have g4427629 : 4427629 ∈ P := S1 4427629 (by norm_num) (by norm_num) (hnz (by norm_num)) 8855257 g8855257 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4427629 g4427629 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5519) h  -- d = 5519: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 5519 = (2 ^ 200) ^ 27 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g573977 : 573977 ∈ P := S2 573977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573977 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 573977 g573977 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5521) h  -- d = 5521: 5 | 320219+1, 19+1
    rw [show (2:ℕ) ^ 5521 = (2 ^ 200) ^ 27 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g320219 : 320219 ∈ P := S2 320219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 320219 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 320219 g320219 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5531) h  -- d = 5531: 13 | 103+1, 571+1
    rw [show (2:ℕ) ^ 5531 = (2 ^ 200) ^ 27 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3528779 : 3528779 ∈ P := S2 3528779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3528779 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 571 g571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5541) h  -- d = 5541: 17 | 11083+1, 398581+1
    rw [show (2:ℕ) ^ 5541 = (2 ^ 200) ^ 27 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11083 : 11083 ∈ P := S2 11083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11083 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11083 g11083 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5569) h  -- d = 5569: 7 | 133657+1, 9547+1
    rw [show (2:ℕ) ^ 5569 = (2 ^ 200) ^ 27 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133657 : 133657 ∈ P := S2 133657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133657 (by norm_num))
    have g9547 : 9547 ∈ P := S1 9547 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 9547 g9547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5583) h  -- d = 5583: 5 | 89329+1, 19+1
    rw [show (2:ℕ) ^ 5583 = (2 ^ 200) ^ 27 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89329 : 89329 ∈ P := S2 89329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89329 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89329 g89329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5585) h  -- d = 5585: 7^2 | 11171+1
    rw [show (2:ℕ) ^ 5585 = (2 ^ 200) ^ 27 * 2 ^ 185 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 185 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11171 : 11171 ∈ P := S2 11171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11171 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11171 g11171 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5619) h  -- d = 5619: 17 | 398581+1, 883+1
    rw [show (2:ℕ) ^ 5619 = (2 ^ 200) ^ 28 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g123619 : 123619 ∈ P := S2 123619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 123619 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 123619 g123619 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 883 g883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5647) h  -- d = 5647: 37^2 | 90353+1
    rw [show (2:ℕ) ^ 5647 = (2 ^ 200) ^ 28 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90353 : 90353 ∈ P := S2 90353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90353 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90353 g90353 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5651) h  -- d = 5651: 5 | 59+1, 19+1
    rw [show (2:ℕ) ^ 5651 = (2 ^ 200) ^ 28 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23903731 : 23903731 ∈ P := S2 23903731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23903731 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 23903731 g23903731 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5659) h  -- d = 5659: 7 | 41+1, 22567+1
    rw [show (2:ℕ) ^ 5659 = (2 ^ 200) ^ 28 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3700987 : 3700987 ∈ P := S2 3700987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3700987 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (by norm_num)
    have g22567 : 22567 ∈ P := S1 22567 (by norm_num) (by norm_num) (hnz (by norm_num)) 3700987 g3700987 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 22567 g22567 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5669) h  -- d = 5669: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5669 = (2 ^ 200) ^ 28 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102043 : 102043 ∈ P := S2 102043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102043 (by norm_num))
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 102043 g102043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5703) h  -- d = 5703: 11 | 43+1, 857+1
    rw [show (2:ℕ) ^ 5703 = (2 ^ 200) ^ 28 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3832417 : 3832417 ∈ P := S2 3832417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3832417 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 3832417 g3832417 (by norm_num)
    have g44563 : 44563 ∈ P := S1 44563 (by norm_num) (by norm_num) (hnz (by norm_num)) 3832417 g3832417 (by norm_num)
    have g857 : 857 ∈ P := S1 857 (by norm_num) (by norm_num) (hnz (by norm_num)) 44563 g44563 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 857 g857 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5737) h  -- d = 5737: 5^2 | 9199+1
    rw [show (2:ℕ) ^ 5737 = (2 ^ 200) ^ 28 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1067083 : 1067083 ∈ P := S2 1067083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1067083 (by norm_num))
    have g9199 : 9199 ∈ P := S1 9199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1067083 g1067083 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9199 g9199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5739) h  -- d = 5739: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 5739 = (2 ^ 200) ^ 28 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g229561 : 229561 ∈ P := S2 229561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229561 (by norm_num))
    have g114781 : 114781 ∈ P := S1 114781 (by norm_num) (by norm_num) (hnz (by norm_num)) 229561 g229561 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 114781 g114781 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5741) h  -- d = 5741: 5 | 29+1, 19+1
    rw [show (2:ℕ) ^ 5741 = (2 ^ 200) ^ 28 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11483 : 11483 ∈ P := S2 11483 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11483 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 11483 g11483 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5779) h  -- d = 5779: 17 | 404531+1, 398581+1
    rw [show (2:ℕ) ^ 5779 = (2 ^ 200) ^ 28 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404531 : 404531 ∈ P := S2 404531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404531 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 404531 g404531 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5783) h  -- d = 5783: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 5783 = (2 ^ 200) ^ 28 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g80963 : 80963 ∈ P := S2 80963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80963 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 80963 g80963 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5789) h  -- d = 5789: 5 | 11579+1, 1111489+1
    rw [show (2:ℕ) ^ 5789 = (2 ^ 200) ^ 28 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11579 : 11579 ∈ P := S2 11579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11579 (by norm_num))
    have g2222977 : 2222977 ∈ P := S2 2222977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2222977 (by norm_num))
    have g1111489 : 1111489 ∈ P := S1 1111489 (by norm_num) (by norm_num) (hnz (by norm_num)) 2222977 g2222977 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11579 g11579 1111489 g1111489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5791) h  -- d = 5791: 5 | 4621219+1, 229+1
    rw [show (2:ℕ) ^ 5791 = (2 ^ 200) ^ 28 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4621219 : 4621219 ∈ P := S2 4621219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4621219 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 4621219 g4621219 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4621219 g4621219 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5793) h  -- d = 5793: 7 | 17981473+1, 2897+1
    rw [show (2:ℕ) ^ 5793 = (2 ^ 200) ^ 28 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17981473 : 17981473 ∈ P := S2 17981473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17981473 (by norm_num))
    have g11587 : 11587 ∈ P := S2 11587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11587 (by norm_num))
    have g2897 : 2897 ∈ P := S1 2897 (by norm_num) (by norm_num) (hnz (by norm_num)) 11587 g11587 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17981473 g17981473 2897 g2897 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5801) h  -- d = 5801: 5 | 16115179+1, 19+1
    rw [show (2:ℕ) ^ 5801 = (2 ^ 200) ^ 29 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16115179 : 16115179 ∈ P := S2 16115179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16115179 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16115179 g16115179 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5813) h  -- d = 5813: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 5813 = (2 ^ 200) ^ 29 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g244147 : 244147 ∈ P := S2 244147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244147 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 244147 g244147 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5827) h  -- d = 5827: 7 | 268043+1, 3191+1
    rw [show (2:ℕ) ^ 5827 = (2 ^ 200) ^ 29 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g268043 : 268043 ∈ P := S2 268043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268043 (by norm_num))
    have g3191 : 3191 ∈ P := S1 3191 (by norm_num) (by norm_num) (hnz (by norm_num)) 268043 g268043 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 268043 g268043 3191 g3191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5839) h  -- d = 5839: 5^2 | 6025849+1
    rw [show (2:ℕ) ^ 5839 = (2 ^ 200) ^ 29 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6025849 : 6025849 ∈ P := S2 6025849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6025849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6025849 g6025849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5843) h  -- d = 5843: 5 | 35059+1, 19+1
    rw [show (2:ℕ) ^ 5843 = (2 ^ 200) ^ 29 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35059 : 35059 ∈ P := S2 35059 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35059 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35059 g35059 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5849) h  -- d = 5849: 5^2 | 11699+1
    rw [show (2:ℕ) ^ 5849 = (2 ^ 200) ^ 29 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11699 : 11699 ∈ P := S2 11699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11699 g11699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5851) h  -- d = 5851: 19 | 398581+1, 4027+1
    rw [show (2:ℕ) ^ 5851 = (2 ^ 200) ^ 29 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g1497857 : 1497857 ∈ P := S2 1497857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1497857 (by norm_num))
    have g8053 : 8053 ∈ P := S1 8053 (by norm_num) (by norm_num) (hnz (by norm_num)) 1497857 g1497857 (by norm_num)
    have g4027 : 4027 ∈ P := S1 4027 (by norm_num) (by norm_num) (hnz (by norm_num)) 8053 g8053 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4027 g4027 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5853) h  -- d = 5853: 7^2 | 234121+1
    rw [show (2:ℕ) ^ 5853 = (2 ^ 200) ^ 29 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g234121 : 234121 ∈ P := S2 234121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234121 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 234121 g234121 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5867) h  -- d = 5867: 37^2 | 82139+1
    rw [show (2:ℕ) ^ 5867 = (2 ^ 200) ^ 29 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g82139 : 82139 ∈ P := S2 82139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82139 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 82139 g82139 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5869) h  -- d = 5869: 19 | 398581+1, 1709+1
    rw [show (2:ℕ) ^ 5869 = (2 ^ 200) ^ 29 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4190467 : 4190467 ∈ P := S2 4190467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4190467 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 4190467 g4190467 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1709 g1709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5879) h  -- d = 5879: 7 | 423289+1, 6047+1
    rw [show (2:ℕ) ^ 5879 = (2 ^ 200) ^ 29 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g423289 : 423289 ∈ P := S2 423289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 423289 (by norm_num))
    have g6047 : 6047 ∈ P := S1 6047 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 6047 g6047 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5903) h  -- d = 5903: 5 | 19+1, 89+1
    rw [show (2:ℕ) ^ 5903 = (2 ^ 200) ^ 29 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g8689217 : 8689217 ∈ P := S2 8689217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8689217 (by norm_num))
    have g1448203 : 1448203 ∈ P := S1 1448203 (by norm_num) (by norm_num) (hnz (by norm_num)) 8689217 g8689217 (by norm_num)
    have g362051 : 362051 ∈ P := S1 362051 (by norm_num) (by norm_num) (hnz (by norm_num)) 1448203 g1448203 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 362051 g362051 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5927) h  -- d = 5927: 5 | 19+1, 239+1
    rw [show (2:ℕ) ^ 5927 = (2 ^ 200) ^ 29 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g177811 : 177811 ∈ P := S2 177811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 177811 (by norm_num))
    have g44453 : 44453 ∈ P := S1 44453 (by norm_num) (by norm_num) (hnz (by norm_num)) 177811 g177811 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 44453 g44453 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5939) h  -- d = 5939: 11^2 | 142537+1
    rw [show (2:ℕ) ^ 5939 = (2 ^ 200) ^ 29 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g142537 : 142537 ∈ P := S2 142537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142537 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 142537 g142537 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5991) h  -- d = 5991: 5^2 | 3163249+1
    rw [show (2:ℕ) ^ 5991 = (2 ^ 200) ^ 29 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6326497 : 6326497 ∈ P := S2 6326497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6326497 (by norm_num))
    have g3163249 : 3163249 ∈ P := S1 3163249 (by norm_num) (by norm_num) (hnz (by norm_num)) 6326497 g6326497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3163249 g3163249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6011) h  -- d = 6011: 5 | 30042979+1, 136559+1
    rw [show (2:ℕ) ^ 6011 = (2 ^ 200) ^ 30 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 11 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30042979 : 30042979 ∈ P := S2 30042979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30042979 (by norm_num))
    have g136559 : 136559 ∈ P := S1 136559 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30042979 g30042979 136559 g136559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6033) h  -- d = 6033: 17 | 398581+1, 184007+1
    rw [show (2:ℕ) ^ 6033 = (2 ^ 200) ^ 30 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g736027 : 736027 ∈ P := S2 736027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 736027 (by norm_num))
    have g184007 : 184007 ∈ P := S1 184007 (by norm_num) (by norm_num) (hnz (by norm_num)) 736027 g736027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 184007 g184007 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6053) h  -- d = 6053: 17 | 398581+1, 67+1
    rw [show (2:ℕ) ^ 6053 = (2 ^ 200) ^ 30 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3631801 : 3631801 ∈ P := S2 3631801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3631801 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 3631801 g3631801 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6067) h  -- d = 6067: 5^2 | 1783699+1
    rw [show (2:ℕ) ^ 6067 = (2 ^ 200) ^ 30 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1783699 : 1783699 ∈ P := S2 1783699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1783699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1783699 g1783699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6079) h  -- d = 6079: 5^2 | 72949+1
    rw [show (2:ℕ) ^ 6079 = (2 ^ 200) ^ 30 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g145897 : 145897 ∈ P := S2 145897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 145897 (by norm_num))
    have g72949 : 72949 ∈ P := S1 72949 (by norm_num) (by norm_num) (hnz (by norm_num)) 145897 g145897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 72949 g72949 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6085) h  -- d = 6085: 13^2 | 337+1
    rw [show (2:ℕ) ^ 6085 = (2 ^ 200) ^ 30 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g292081 : 292081 ∈ P := S2 292081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292081 (by norm_num))
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 292081 g292081 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6101) h  -- d = 6101: 19 | 398581+1, 113+1
    rw [show (2:ℕ) ^ 6101 = (2 ^ 200) ^ 30 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12203 : 12203 ∈ P := S2 12203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12203 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 12203 g12203 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6113) h  -- d = 6113: 17 | 398581+1, 1019+1
    rw [show (2:ℕ) ^ 6113 = (2 ^ 200) ^ 30 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g12227 : 12227 ∈ P := S2 12227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12227 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 12227 g12227 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1019 g1019 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6151) h  -- d = 6151: 7 | 13+1, 307+1
    rw [show (2:ℕ) ^ 6151 = (2 ^ 200) ^ 30 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3432259 : 3432259 ∈ P := S2 3432259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3432259 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432259 g3432259 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 3432259 g3432259 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6155) h  -- d = 6155: 103 | 617+1, 7621+1
    rw [show (2:ℕ) ^ 6155 = (2 ^ 200) ^ 30 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 155 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g640121 : 640121 ∈ P := S2 640121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 640121 (by norm_num))
    have g15241 : 15241 ∈ P := S1 15241 (by norm_num) (by norm_num) (hnz (by norm_num)) 640121 g640121 (by norm_num)
    have g7621 : 7621 ∈ P := S1 7621 (by norm_num) (by norm_num) (hnz (by norm_num)) 15241 g15241 (by norm_num)
    exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 7621 g7621 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6163) h  -- d = 6163: 43^2 | 36979+1
    rw [show (2:ℕ) ^ 6163 = (2 ^ 200) ^ 30 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36979 : 36979 ∈ P := S2 36979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36979 (by norm_num))
    exact S6 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 36979 g36979 (by norm_num)

theorem s232_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6173) h  -- d = 6173: 7^2 | 12347+1
    rw [show (2:ℕ) ^ 6173 = (2 ^ 200) ^ 30 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12347 : 12347 ∈ P := S2 12347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12347 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12347 g12347 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6189) h  -- d = 6189: 5 | 12379+1, 619+1
    rw [show (2:ℕ) ^ 6189 = (2 ^ 200) ^ 30 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12379 : 12379 ∈ P := S2 12379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12379 (by norm_num))
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 12379 g12379 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12379 g12379 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6197) h  -- d = 6197: 5 | 644489+1, 19+1
    rw [show (2:ℕ) ^ 6197 = (2 ^ 200) ^ 30 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g644489 : 644489 ∈ P := S2 644489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 644489 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 644489 g644489 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6199) h  -- d = 6199: 13^2 | 892657+1
    rw [show (2:ℕ) ^ 6199 = (2 ^ 200) ^ 30 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g892657 : 892657 ∈ P := S2 892657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 892657 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 892657 g892657 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6263) h  -- d = 6263: 17 | 398581+1, 271+1
    rw [show (2:ℕ) ^ 6263 = (2 ^ 200) ^ 31 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g20480011 : 20480011 ∈ P := S2 20480011 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20480011 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 20480011 g20480011 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6269) h  -- d = 6269: 19 | 12539+1, 398581+1
    rw [show (2:ℕ) ^ 6269 = (2 ^ 200) ^ 31 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12539 : 12539 ∈ P := S2 12539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12539 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12539 g12539 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6287) h  -- d = 6287: 17 | 502961+1, 398581+1
    rw [show (2:ℕ) ^ 6287 = (2 ^ 200) ^ 31 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 87 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g502961 : 502961 ∈ P := S2 502961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 502961 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 502961 g502961 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6295) h  -- d = 6295: 19 | 398581+1, 151+1
    rw [show (2:ℕ) ^ 6295 = (2 ^ 200) ^ 31 * 2 ^ 95 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 95 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4368731 : 4368731 ∈ P := S2 4368731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4368731 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4368731 g4368731 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 151 g151 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6299) h  -- d = 6299: 5 | 390539+1, 19+1
    rw [show (2:ℕ) ^ 6299 = (2 ^ 200) ^ 31 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g390539 : 390539 ∈ P := S2 390539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 390539 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 390539 g390539 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6317) h  -- d = 6317: 5 | 1478179+1, 6719+1
    rw [show (2:ℕ) ^ 6317 = (2 ^ 200) ^ 31 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1478179 : 1478179 ∈ P := S2 1478179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478179 (by norm_num))
    have g6719 : 6719 ∈ P := S1 6719 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478179 g1478179 6719 g6719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6329) h  -- d = 6329: 5 | 12659+1, 19+1
    rw [show (2:ℕ) ^ 6329 = (2 ^ 200) ^ 31 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12659 : 12659 ∈ P := S2 12659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12659 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12659 g12659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6337) h  -- d = 6337: 19 | 215459+1, 398581+1
    rw [show (2:ℕ) ^ 6337 = (2 ^ 200) ^ 31 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g215459 : 215459 ∈ P := S2 215459 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215459 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 215459 g215459 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6343) h  -- d = 6343: 7 | 16547+1, 13+1
    rw [show (2:ℕ) ^ 6343 = (2 ^ 200) ^ 31 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g761161 : 761161 ∈ P := S2 761161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 761161 (by norm_num))
    have g16547 : 16547 ∈ P := S1 16547 (by norm_num) (by norm_num) (hnz (by norm_num)) 761161 g761161 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16547 g16547 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6361) h  -- d = 6361: 7 | 7442371+1, 2029+1
    rw [show (2:ℕ) ^ 6361 = (2 ^ 200) ^ 31 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7442371 : 7442371 ∈ P := S2 7442371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7442371 (by norm_num))
    have g2029 : 2029 ∈ P := S1 2029 (by norm_num) (by norm_num) (hnz (by norm_num)) 7442371 g7442371 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7442371 g7442371 2029 g2029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6367) h  -- d = 6367: 5 | 16979+1, 19+1
    rw [show (2:ℕ) ^ 6367 = (2 ^ 200) ^ 31 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101873 : 101873 ∈ P := S2 101873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101873 (by norm_num))
    have g16979 : 16979 ∈ P := S1 16979 (by norm_num) (by norm_num) (hnz (by norm_num)) 101873 g101873 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16979 g16979 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6379) h  -- d = 6379: 7 | 2573927+1, 13+1
    rw [show (2:ℕ) ^ 6379 = (2 ^ 200) ^ 31 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10295707 : 10295707 ∈ P := S2 10295707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10295707 (by norm_num))
    have g2573927 : 2573927 ∈ P := S1 2573927 (by norm_num) (by norm_num) (hnz (by norm_num)) 10295707 g10295707 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2573927 g2573927 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6397) h  -- d = 6397: 5^2 | 199+1
    rw [show (2:ℕ) ^ 6397 = (2 ^ 200) ^ 31 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g614113 : 614113 ∈ P := S2 614113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 614113 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 614113 g614113 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6449) h  -- d = 6449: 5^2 | 12899+1
    rw [show (2:ℕ) ^ 6449 = (2 ^ 200) ^ 32 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12899 : 12899 ∈ P := S2 12899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12899 g12899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6451) h  -- d = 6451: 17 | 398581+1, 67931+1
    rw [show (2:ℕ) ^ 6451 = (2 ^ 200) ^ 32 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 51 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g8966891 : 8966891 ∈ P := S2 8966891 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8966891 (by norm_num))
    have g67931 : 67931 ∈ P := S1 67931 (by norm_num) (by norm_num) (hnz (by norm_num)) 8966891 g8966891 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67931 g67931 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6455) h  -- d = 6455: 11 | 2^6455+1, 263+1
    rw [show (2:ℕ) ^ 6455 = (2 ^ 200) ^ 32 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28403 : 28403 ∈ P := S2 28403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28403 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 28403 g28403 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 263 g263 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6485) h  -- d = 6485: 19 | 37003411+1, 398581+1
    rw [show (2:ℕ) ^ 6485 = (2 ^ 200) ^ 32 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37003411 : 37003411 ∈ P := S2 37003411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37003411 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37003411 g37003411 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6521) h  -- d = 6521: 17 | 398581+1, 1087+1
    rw [show (2:ℕ) ^ 6521 = (2 ^ 200) ^ 32 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g13043 : 13043 ∈ P := S2 13043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13043 (by norm_num))
    have g1087 : 1087 ∈ P := S1 1087 (by norm_num) (by norm_num) (hnz (by norm_num)) 13043 g13043 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 1087 g1087 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6537) h  -- d = 6537: 11^2 | 241+1
    rw [show (2:ℕ) ^ 6537 = (2 ^ 200) ^ 32 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104593 : 104593 ∈ P := S2 104593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104593 (by norm_num))
    have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 104593 g104593 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6563) h  -- d = 6563: 5 | 36595289+1, 19+1
    rw [show (2:ℕ) ^ 6563 = (2 ^ 200) ^ 32 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36595289 : 36595289 ∈ P := S2 36595289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36595289 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 36595289 g36595289 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6569) h  -- d = 6569: 19 | 52553+1, 398581+1
    rw [show (2:ℕ) ^ 6569 = (2 ^ 200) ^ 32 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52553 : 52553 ∈ P := S2 52553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52553 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 52553 g52553 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6571) h  -- d = 6571: 5 | 28899259+1, 59+1
    rw [show (2:ℕ) ^ 6571 = (2 ^ 200) ^ 32 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28899259 : 28899259 ∈ P := S2 28899259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28899259 (by norm_num))
    have g105137 : 105137 ∈ P := S2 105137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105137 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 105137 g105137 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28899259 g28899259 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6621) h  -- d = 6621: 5 | 119179+1, 59+1
    rw [show (2:ℕ) ^ 6621 = (2 ^ 200) ^ 33 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g119179 : 119179 ∈ P := S2 119179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119179 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 119179 g119179 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 119179 g119179 59 g59 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6639) h  -- d = 6639: 5 | 79669+1, 19+1
    rw [show (2:ℕ) ^ 6639 = (2 ^ 200) ^ 33 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g159337 : 159337 ∈ P := S2 159337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159337 (by norm_num))
    have g79669 : 79669 ∈ P := S1 79669 (by norm_num) (by norm_num) (hnz (by norm_num)) 159337 g159337 (by norm_num)
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79669 g79669 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6653) h  -- d = 6653: 5 | 971339+1, 29+1
    rw [show (2:ℕ) ^ 6653 = (2 ^ 200) ^ 33 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g971339 : 971339 ∈ P := S2 971339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 971339 (by norm_num))
    have g159673 : 159673 ∈ P := S2 159673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159673 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 159673 g159673 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 971339 g971339 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6661) h  -- d = 6661: 73^2 | 31973+1
    rw [show (2:ℕ) ^ 6661 = (2 ^ 200) ^ 33 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 61 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g319729 : 319729 ∈ P := S2 319729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319729 (by norm_num))
    have g31973 : 31973 ∈ P := S1 31973 (by norm_num) (by norm_num) (hnz (by norm_num)) 319729 g319729 (by norm_num)
    exact S6 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 31973 g31973 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 6673) h  -- d = 6673: 5 | 40745339+1, 19+1
    rw [show (2:ℕ) ^ 6673 = (2 ^ 200) ^ 33 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40745339 : 40745339 ∈ P := S2 40745339 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40745339 (by norm_num))
    have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40745339 g40745339 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem s232_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    ∀ d ∈ (({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709} : Finset ℕ) ∪
      ({3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051} : Finset ℕ) ∪
      ({4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373} : Finset ℕ) ∪
      ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679} : Finset ℕ) ∪
      ({4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 5011, 5039, 5081, 5091, 5113} : Finset ℕ) ∪
      ({5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455} : Finset ℕ) ∪
      ({5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801} : Finset ℕ) ∪
      ({5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} : Finset ℕ) ∪
      ({6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569} : Finset ℕ) ∪
      ({6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact s232_c0 hP h3P E d h
  · exact s232_c1 hP h3P E d h
  · exact s232_c2 hP h3P E d h
  · exact s232_c3 hP h3P E d h
  · exact s232_c4 hP h3P E d h
  · exact s232_c5 hP h3P E d h
  · exact s232_c6 hP h3P E d h
  · exact s232_c7 hP h3P E d h
  · exact s232_c8 hP h3P E d h
  · exact s232_c9 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 => ?_⟩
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
  have t1 := s232_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947} ∪
      {3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441} ∪
      {4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971} ∪
      {5011, 5039, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585} ∪
      {5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} ∪
      {6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569, 6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ),
      1 * k ∈ (({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709} : Finset ℕ) ∪
      ({3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947, 3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051} : Finset ℕ) ∪
      ({4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373} : Finset ℕ) ∪
      ({4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679} : Finset ℕ) ∪
      ({4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 5011, 5039, 5081, 5091, 5113} : Finset ℕ) ∪
      ({5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455} : Finset ℕ) ∪
      ({5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801} : Finset ℕ) ∪
      ({5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} : Finset ℕ) ∪
      ({6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569} : Finset ℕ) ∪
      ({6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({3407, 3413, 3437, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3533, 3545, 3547, 3581, 3583, 3593, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3941, 3947} ∪
      {3963, 3967, 3989, 4001, 4007, 4013, 4019, 4027, 4049, 4051, 4073, 4079, 4099, 4111, 4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441} ∪
      {4451, 4463, 4467, 4481, 4483, 4493, 4501, 4513, 4517, 4547, 4561, 4603, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4749, 4783, 4791, 4793, 4801, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971} ∪
      {5011, 5039, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5259, 5279, 5303, 5305, 5309, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5521, 5531, 5541, 5569, 5583, 5585} ∪
      {5619, 5647, 5651, 5659, 5669, 5703, 5737, 5739, 5741, 5779, 5783, 5789, 5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5851, 5853, 5867, 5869, 5879, 5903, 5927, 5939, 5991, 6011, 6033, 6053, 6067, 6079, 6085, 6101, 6113, 6151, 6155, 6163} ∪
      {6173, 6189, 6197, 6199, 6263, 6269, 6287, 6295, 6299, 6317, 6329, 6337, 6343, 6361, 6367, 6379, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6563, 6569, 6571, 6621, 6639, 6653, 6661, 6673} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 818 = 409
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
