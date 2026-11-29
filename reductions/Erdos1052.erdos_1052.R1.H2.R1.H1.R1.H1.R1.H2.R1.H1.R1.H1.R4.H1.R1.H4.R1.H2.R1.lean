import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H4.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H4.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 11, a = padicValNat 2 n is odd, a >= 262, and a satisfies the other conditions of the parent hypothesis)
-- by whether a = padicValNat 2 n is an odd multiple of 409 (the smallest class d = 1 mod 2 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^11 + 1) prod (p + 1) = 2^(a+1) 3^11 prod p over the simple primes p.
-- Since a = 1 mod 2, only classes d = 1 mod 2 matter. The new classes d = 1k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 2k <> 1k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   hd2144ae_sieve: a is no odd multiple of any of 216 new values d = 1 mod 2, 3217 <= d <= 5991,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^11 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (143), a prime dividing both 2^d+1 and some p+1 (6), a square dividing some p+1 (57), a prime dividing both 3^11+1 and some p+1 (10).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 818 = 409.   H2 (OPEN): a mod 818 <> 409.
-- Both keep all parent conditions except the parent's list of k (classes 1k up to 3215), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (ab4_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 818 = 409.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 = 409 →
    (∀ k ∈ ({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647} ∪
      {3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113, 4139, 4143, 4145, 4151, 4157} ∪
      {4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673} ∪
      {4679, 4703, 4723, 4729, 4741, 4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213} ∪
      {5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} ∪
      {5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card ≤ 2 →
    padicValNat 2 n % 8 = 7 →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 818 <> 409.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    (∀ k ∈ ({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647} ∪
      {3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113, 4139, 4143, 4145, 4151, 4157} ∪
      {4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673} ∪
      {4679, 4703, 4723, 4729, 4741, 4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213} ∪
      {5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} ∪
      {5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k) →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card ≤ 2 →
    padicValNat 2 n % 8 = 7 →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem hd2144ae_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3217) h  -- d = 3217: 5 | 569+1, 19+1
    rw [show (2:ℕ) ^ 3217 = (2 ^ 200) ^ 16 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7489177 : 7489177 ∈ P := S2 7489177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7489177 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 7489177 g7489177 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3221) h  -- d = 3221: 7 | 1091+1, 13+1
    rw [show (2:ℕ) ^ 3221 = (2 ^ 200) ^ 16 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135283 : 135283 ∈ P := S2 135283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135283 (by norm_num))
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 135283 g135283 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3241) h  -- d = 3241: 17 | 10377683+1, 67+1
    rw [show (2:ℕ) ^ 3241 = (2 ^ 200) ^ 16 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10377683 : 10377683 ∈ P := S2 10377683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10377683 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 10377683 g10377683 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3253) h  -- d = 3253: 5 | 7229+1, 117109+1
    rw [show (2:ℕ) ^ 3253 = (2 ^ 200) ^ 16 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 53 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130121 : 130121 ∈ P := S2 130121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130121 (by norm_num))
    have g7229 : 7229 ∈ P := S1 7229 (by norm_num) (by norm_num) (hnz (by norm_num)) 130121 g130121 (by norm_num)
    have g234217 : 234217 ∈ P := S2 234217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 234217 (by norm_num))
    have g117109 : 117109 ∈ P := S1 117109 (by norm_num) (by norm_num) (hnz (by norm_num)) 234217 g234217 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7229 g7229 117109 g117109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3265) h  -- d = 3265: 11 | 2^3265+1, 109+1
    rw [show (2:ℕ) ^ 3265 = (2 ^ 200) ^ 16 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 65 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 109 g109 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3273) h  -- d = 3273: 7 | 1637+1, 13+1
    rw [show (2:ℕ) ^ 3273 = (2 ^ 200) ^ 16 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6547 : 6547 ∈ P := S2 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6547 (by norm_num))
    have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3307) h  -- d = 3307: 11^2 | 19843+1
    rw [show (2:ℕ) ^ 3307 = (2 ^ 200) ^ 16 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19843 : 19843 ∈ P := S2 19843 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19843 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 19843 g19843 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3323) h  -- d = 3323: 7 | 3877+1, 83+1
    rw [show (2:ℕ) ^ 3323 = (2 ^ 200) ^ 16 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g46523 : 46523 ∈ P := S2 46523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46523 (by norm_num))
    have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 46523 g46523 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3877 g3877 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3329) h  -- d = 3329: 5 | 6659+1, 19+1
    rw [show (2:ℕ) ^ 3329 = (2 ^ 200) ^ 16 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6659 : 6659 ∈ P := S2 6659 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6659 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6659 g6659 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3331) h  -- d = 3331: 7^2 | 97+1
    rw [show (2:ℕ) ^ 3331 = (2 ^ 200) ^ 16 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15609067 : 15609067 ∈ P := S2 15609067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15609067 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 15609067 g15609067 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3347) h  -- d = 3347: 5 | 4197139+1, 9539+1
    rw [show (2:ℕ) ^ 3347 = (2 ^ 200) ^ 16 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4197139 : 4197139 ∈ P := S2 4197139 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4197139 (by norm_num))
    have g209857 : 209857 ∈ P := S1 209857 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 (by norm_num)
    have g9539 : 9539 ∈ P := S1 9539 (by norm_num) (by norm_num) (hnz (by norm_num)) 209857 g209857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4197139 g4197139 9539 g9539 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3361) h  -- d = 3361: 83 | 8963+1, 331+1
    rw [show (2:ℕ) ^ 3361 = (2 ^ 200) ^ 16 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g53777 : 53777 ∈ P := S2 53777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53777 (by norm_num))
    have g8963 : 8963 ∈ P := S1 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) 53777 g53777 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3365) h  -- d = 3365: 17 | 464371+1, 67+1
    rw [show (2:ℕ) ^ 3365 = (2 ^ 200) ^ 16 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g464371 : 464371 ∈ P := S2 464371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 464371 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 464371 g464371 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3369) h  -- d = 3369: 7^2 | 293+1
    rw [show (2:ℕ) ^ 3369 = (2 ^ 200) ^ 16 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26953 : 26953 ∈ P := S2 26953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26953 (by norm_num))
    have g13477 : 13477 ∈ P := S1 13477 (by norm_num) (by norm_num) (hnz (by norm_num)) 26953 g26953 (by norm_num)
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477 g13477 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 293 g293 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3371) h  -- d = 3371: 29^2 | 809041+1
    rw [show (2:ℕ) ^ 3371 = (2 ^ 200) ^ 16 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1618081 : 1618081 ∈ P := S2 1618081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1618081 (by norm_num))
    have g809041 : 809041 ∈ P := S1 809041 (by norm_num) (by norm_num) (hnz (by norm_num)) 1618081 g1618081 (by norm_num)
    exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 809041 g809041 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3373) h  -- d = 3373: 7 | 181+1, 2059217+1
    rw [show (2:ℕ) ^ 3373 = (2 ^ 200) ^ 16 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g647617 : 647617 ∈ P := S2 647617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 647617 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 647617 g647617 (by norm_num)
    have g8236867 : 8236867 ∈ P := S2 8236867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8236867 (by norm_num))
    have g2059217 : 2059217 ∈ P := S1 2059217 (by norm_num) (by norm_num) (hnz (by norm_num)) 8236867 g8236867 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 2059217 g2059217 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3389) h  -- d = 3389: 7^2 | 2365523+1
    rw [show (2:ℕ) ^ 3389 = (2 ^ 200) ^ 16 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2365523 : 2365523 ∈ P := S2 2365523 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2365523 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2365523 g2365523 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3413) h  -- d = 3413: 5 | 569+1, 19+1
    rw [show (2:ℕ) ^ 3413 = (2 ^ 200) ^ 17 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6827 : 6827 ∈ P := S2 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6827 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 6827 g6827 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 569 g569 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3421) h  -- d = 3421: 19 | 683+1, 64067+1
    rw [show (2:ℕ) ^ 3421 = (2 ^ 200) ^ 17 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g683 : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 683 (by norm_num))
    have g64067 : 64067 ∈ P := S2 64067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64067 (by norm_num))
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 64067 g64067 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3437) h  -- d = 3437: 11 | 43+1, 89363+1
    rw [show (2:ℕ) ^ 3437 = (2 ^ 200) ^ 17 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 37 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g89363 : 89363 ∈ P := S2 89363 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89363 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 89363 g89363 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3443) h  -- d = 3443: 5 | 37790369+1, 19+1
    rw [show (2:ℕ) ^ 3443 = (2 ^ 200) ^ 17 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37790369 : 37790369 ∈ P := S2 37790369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37790369 (by norm_num))
    have g683 : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 683 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 37790369 g37790369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3447) h  -- d = 3447: 17 | 67+1, 373+1
    rw [show (2:ℕ) ^ 3447 = (2 ^ 200) ^ 17 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5342851 : 5342851 ∈ P := S2 5342851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5342851 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 5342851 g5342851 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 373 g373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3449) h  -- d = 3449: 5^2 | 6899+1
    rw [show (2:ℕ) ^ 3449 = (2 ^ 200) ^ 17 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6899 : 6899 ∈ P := S2 6899 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6899 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6899 g6899 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3457) h  -- d = 3457: 7 | 55313+1, 83+1
    rw [show (2:ℕ) ^ 3457 = (2 ^ 200) ^ 17 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55313 : 55313 ∈ P := S2 55313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55313 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 55313 g55313 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3489) h  -- d = 3489: 7^2 | 307033+1
    rw [show (2:ℕ) ^ 3489 = (2 ^ 200) ^ 17 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g307033 : 307033 ∈ P := S2 307033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 307033 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307033 g307033 (by norm_num)

theorem hd2144ae_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3511) h  -- d = 3511: 17 | 1537819+1, 67+1
    rw [show (2:ℕ) ^ 3511 = (2 ^ 200) ^ 17 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1537819 : 1537819 ∈ P := S2 1537819 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1537819 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1537819 g1537819 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3521) h  -- d = 3521: 7^2 | 587+1
    rw [show (2:ℕ) ^ 3521 = (2 ^ 200) ^ 17 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 121 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7043 : 7043 ∈ P := S2 7043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7043 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 7043 g7043 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3523) h  -- d = 3523: 19 | 37+1, 683+1
    rw [show (2:ℕ) ^ 3523 = (2 ^ 200) ^ 17 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1627 : 1627 ∈ P := S2 1627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1627 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1627 g1627 (by norm_num)
    have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2731 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 683 g683 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3533) h  -- d = 3533: 17 | 67+1, 42397+1
    rw [show (2:ℕ) ^ 3533 = (2 ^ 200) ^ 17 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g84793 : 84793 ∈ P := S2 84793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84793 (by norm_num))
    have g42397 : 42397 ∈ P := S1 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) 84793 g84793 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 42397 g42397 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3545) h  -- d = 3545: 11 | 2^3545+1, 263+1
    rw [show (2:ℕ) ^ 3545 = (2 ^ 200) ^ 17 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g340321 : 340321 ∈ P := S2 340321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 340321 (by norm_num))
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 340321 g340321 (by norm_num)
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 263 g263 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3547) h  -- d = 3547: 17 | 21283+1, 67+1
    rw [show (2:ℕ) ^ 3547 = (2 ^ 200) ^ 17 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21283 : 21283 ∈ P := S2 21283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21283 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 21283 g21283 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3581) h  -- d = 3581: 5 | 89+1, 29+1
    rw [show (2:ℕ) ^ 3581 = (2 ^ 200) ^ 17 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23462713 : 23462713 ∈ P := S2 23462713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23462713 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 23462713 g23462713 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 29 g29 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3609) h  -- d = 3609: 5 | 19+1, 7219+1
    rw [show (2:ℕ) ^ 3609 = (2 ^ 200) ^ 18 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19 (by norm_num))
    have g7219 : 7219 ∈ P := S2 7219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7219 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 7219 g7219 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3631) h  -- d = 3631: 7 | 13+1, 419+1
    rw [show (2:ℕ) ^ 3631 = (2 ^ 200) ^ 18 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21787 : 21787 ∈ P := S2 21787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21787 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 21787 g21787 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3643) h  -- d = 3643: 5 | 21859+1, 929+1
    rw [show (2:ℕ) ^ 3643 = (2 ^ 200) ^ 18 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87433 : 87433 ∈ P := S2 87433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87433 (by norm_num))
    have g43717 : 43717 ∈ P := S1 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) 87433 g87433 (by norm_num)
    have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
    have g4080161 : 4080161 ∈ P := S2 4080161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4080161 (by norm_num))
    have g680027 : 680027 ∈ P := S1 680027 (by norm_num) (by norm_num) (hnz (by norm_num)) 4080161 g4080161 (by norm_num)
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 680027 g680027 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21859 g21859 929 g929 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3647) h  -- d = 3647: 11 | 43+1, 501203+1
    rw [show (2:ℕ) ^ 3647 = (2 ^ 200) ^ 18 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 501203 g501203 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3659) h  -- d = 3659: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 3659 = (2 ^ 200) ^ 18 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3183331 : 3183331 ∈ P := S2 3183331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3183331 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 3183331 g3183331 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3665) h  -- d = 3665: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 3665 = (2 ^ 200) ^ 18 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 65 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7331 : 7331 ∈ P := S2 7331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7331 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 7331 g7331 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3671) h  -- d = 3671: 17 | 67+1, 5507+1
    rw [show (2:ℕ) ^ 3671 = (2 ^ 200) ^ 18 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g22027 : 22027 ∈ P := S2 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22027 (by norm_num))
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 5507 g5507 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3673) h  -- d = 3673: 5 | 19+1, 829+1
    rw [show (2:ℕ) ^ 3673 = (2 ^ 200) ^ 18 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g440761 : 440761 ∈ P := S2 440761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440761 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g1657 : 1657 ∈ P := S1 1657 (by norm_num) (by norm_num) (hnz (by norm_num)) 440761 g440761 (by norm_num)
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 1657 g1657 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 829 g829 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3727) h  -- d = 3727: 7 | 797579+1, 83+1
    rw [show (2:ℕ) ^ 3727 = (2 ^ 200) ^ 18 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 127 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797579 : 797579 ∈ P := S2 797579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797579 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 797579 g797579 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3761) h  -- d = 3761: 17 | 30089+1, 67+1
    rw [show (2:ℕ) ^ 3761 = (2 ^ 200) ^ 18 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30089 : 30089 ∈ P := S2 30089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30089 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30089 g30089 67 g67 (by norm_num) (by norm_num)) (by norm_num)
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

theorem hd2144ae_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3917) h  -- d = 3917: 67 | 3^11+1, 1741+1
    rw [show (2:ℕ) ^ 3917 = (2 ^ 200) ^ 19 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31337 : 31337 ∈ P := S2 31337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31337 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 31337 g31337 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3919) h  -- d = 3919: 5 | 30967939+1, 29+1
    rw [show (2:ℕ) ^ 3919 = (2 ^ 200) ^ 19 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30967939 : 30967939 ∈ P := S2 30967939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30967939 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 30967939 g30967939 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3923) h  -- d = 3923: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 3923 = (2 ^ 200) ^ 19 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 123 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10953017 : 10953017 ∈ P := S2 10953017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10953017 (by norm_num))
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 10953017 g10953017 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3929) h  -- d = 3929: 5 | 2640289+1, 264029+1
    rw [show (2:ℕ) ^ 3929 = (2 ^ 200) ^ 19 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 129 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2640289 : 2640289 ∈ P := S2 2640289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640289 (by norm_num))
    have g264029 : 264029 ∈ P := S1 264029 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640289 g2640289 264029 g264029 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3947) h  -- d = 3947: 11 | 307+1, 131+1
    rw [show (2:ℕ) ^ 3947 = (2 ^ 200) ^ 19 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55259 : 55259 ∈ P := S2 55259 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55259 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 55259 g55259 (by norm_num)
    have g1641953 : 1641953 ∈ P := S2 1641953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641953 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641953 g1641953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3963) h  -- d = 3963: 7 | 307+1, 83+1
    rw [show (2:ℕ) ^ 3963 = (2 ^ 200) ^ 19 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 163 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87187 : 87187 ∈ P := S2 87187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87187 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 87187 g87187 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 3989) h  -- d = 3989: 17 | 295187+1, 67+1
    rw [show (2:ℕ) ^ 3989 = (2 ^ 200) ^ 19 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g295187 : 295187 ∈ P := S2 295187 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295187 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 295187 g295187 67 g67 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4013) h  -- d = 4013: 19 | 2094787+1, 227+1
    rw [show (2:ℕ) ^ 4013 = (2 ^ 200) ^ 20 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2094787 : 2094787 ∈ P := S2 2094787 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2094787 (by norm_num))
    have g224729 : 224729 ∈ P := S2 224729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224729 (by norm_num))
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 224729 g224729 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2094787 g2094787 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4019) h  -- d = 4019: 5 | 59+1, 29+1
    rw [show (2:ℕ) ^ 4019 = (2 ^ 200) ^ 20 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1286081 : 1286081 ∈ P := S2 1286081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1286081 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 1286081 g1286081 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4027) h  -- d = 4027: 7^2 | 2673929+1
    rw [show (2:ℕ) ^ 4027 = (2 ^ 200) ^ 20 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2673929 : 2673929 ∈ P := S2 2673929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2673929 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2673929 g2673929 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4043) h  -- d = 4043: 19 | 64067+1, 683+1
    rw [show (2:ℕ) ^ 4043 = (2 ^ 200) ^ 20 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g64067 : 64067 ∈ P := S2 64067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64067 (by norm_num))
    have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2731 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 64067 g64067 683 g683 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4099) h  -- d = 4099: 7 | 2164273+1, 83+1
    rw [show (2:ℕ) ^ 4099 = (2 ^ 200) ^ 20 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2164273 : 2164273 ∈ P := S2 2164273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2164273 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2164273 g2164273 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4111) h  -- d = 4111: 67 | 3^11+1, 1741+1
    rw [show (2:ℕ) ^ 4111 = (2 ^ 200) ^ 20 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 111 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1274411 : 1274411 ∈ P := S2 1274411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1274411 (by norm_num))
    have g1741 : 1741 ∈ P := S1 1741 (by norm_num) (by norm_num) (hnz (by norm_num)) 1274411 g1274411 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 1741 g1741 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4113) h  -- d = 4113: 5^2 | 349+1
    rw [show (2:ℕ) ^ 4113 = (2 ^ 200) ^ 20 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g995347 : 995347 ∈ P := S2 995347 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 995347 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 995347 g995347 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)

theorem hd2144ae_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4195) h  -- d = 4195: 7 | 25171+1, 83+1
    rw [show (2:ℕ) ^ 4195 = (2 ^ 200) ^ 20 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 195 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25171 : 25171 ∈ P := S2 25171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25171 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25171 g25171 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4201) h  -- d = 4201: 17 | 67217+1, 67+1
    rw [show (2:ℕ) ^ 4201 = (2 ^ 200) ^ 21 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67217 : 67217 ∈ P := S2 67217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67217 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67217 g67217 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4213) h  -- d = 4213: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 4213 = (2 ^ 200) ^ 21 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g683 : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 683 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    have g143243 : 143243 ∈ P := S2 143243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 143243 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 143243 g143243 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4229) h  -- d = 4229: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 4229 = (2 ^ 200) ^ 21 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 29 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g76123 : 76123 ∈ P := S2 76123 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76123 (by norm_num))
    have g19031 : 19031 ∈ P := S1 19031 (by norm_num) (by norm_num) (hnz (by norm_num)) 76123 g76123 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19031 g19031 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4259) h  -- d = 4259: 5 | 51109+1, 19+1
    rw [show (2:ℕ) ^ 4259 = (2 ^ 200) ^ 21 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102217 : 102217 ∈ P := S2 102217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102217 (by norm_num))
    have g51109 : 51109 ∈ P := S1 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102217 g102217 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4269) h  -- d = 4269: 7 | 8539+1, 83+1
    rw [show (2:ℕ) ^ 4269 = (2 ^ 200) ^ 21 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8539 : 8539 ∈ P := S2 8539 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8539 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8539 g8539 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4271) h  -- d = 4271: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 4271 = (2 ^ 200) ^ 21 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 71 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g538147 : 538147 ∈ P := S2 538147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 538147 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 538147 g538147 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4273) h  -- d = 4273: 7 | 4922497+1, 83+1
    rw [show (2:ℕ) ^ 4273 = (2 ^ 200) ^ 21 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4922497 : 4922497 ∈ P := S2 4922497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4922497 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4922497 g4922497 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4285) h  -- d = 4285: 67 | 3^11+1, 9781+1
    rw [show (2:ℕ) ^ 4285 = (2 ^ 200) ^ 21 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 85 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g899851 : 899851 ∈ P := S2 899851 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 899851 (by norm_num))
    have g9781 : 9781 ∈ P := S1 9781 (by norm_num) (by norm_num) (hnz (by norm_num)) 899851 g899851 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 9781 g9781 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4341) h  -- d = 4341: 67 | 3^11+1, 10853+1
    rw [show (2:ℕ) ^ 4341 = (2 ^ 200) ^ 21 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43411 : 43411 ∈ P := S2 43411 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43411 (by norm_num))
    have g10853 : 10853 ∈ P := S1 10853 (by norm_num) (by norm_num) (hnz (by norm_num)) 43411 g43411 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 10853 g10853 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4349) h  -- d = 4349: 5^2 | 8699+1
    rw [show (2:ℕ) ^ 4349 = (2 ^ 200) ^ 21 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8699 : 8699 ∈ P := S2 8699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8699 g8699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4357) h  -- d = 4357: 67 | 3^11+1, 937+1
    rw [show (2:ℕ) ^ 4357 = (2 ^ 200) ^ 21 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174281 : 174281 ∈ P := S2 174281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174281 (by norm_num))
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 174281 g174281 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 937 g937 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4373) h  -- d = 4373: 5 | 163259+1, 19+1
    rw [show (2:ℕ) ^ 4373 = (2 ^ 200) ^ 21 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 173 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g979553 : 979553 ∈ P := S2 979553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 979553 (by norm_num))
    have g163259 : 163259 ∈ P := S1 163259 (by norm_num) (by norm_num) (hnz (by norm_num)) 979553 g979553 (by norm_num)
    have g907 : 907 ∈ P := S1 907 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 907 g907 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 163259 g163259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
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

theorem hd2144ae_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4741} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4421) h  -- d = 4421: 5 | 79579+1, 29+1
    rw [show (2:ℕ) ^ 4421 = (2 ^ 200) ^ 22 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79579 : 79579 ∈ P := S2 79579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79579 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79579 g79579 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4441) h  -- d = 4441: 7 | 79939+1, 13+1
    rw [show (2:ℕ) ^ 4441 = (2 ^ 200) ^ 22 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79939 : 79939 ∈ P := S2 79939 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79939 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 79939 g79939 13 g13 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4481) h  -- d = 4481: 83 | 8963+1, 331+1
    rw [show (2:ℕ) ^ 4481 = (2 ^ 200) ^ 22 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8963 : 8963 ∈ P := S2 8963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8963 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8963 g8963 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4483) h  -- d = 4483: 5^2 | 2716699+1
    rw [show (2:ℕ) ^ 4483 = (2 ^ 200) ^ 22 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 83 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2716699 : 2716699 ∈ P := S2 2716699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2716699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2716699 g2716699 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4499) h  -- d = 4499: 7 | 35993+1, 13+1
    rw [show (2:ℕ) ^ 4499 = (2 ^ 200) ^ 22 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 99 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35993 : 35993 ∈ P := S2 35993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35993 (by norm_num))
    have g857 : 857 ∈ P := S1 857 (by norm_num) (by norm_num) (hnz (by norm_num)) 35993 g35993 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 857 g857 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35993 g35993 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4501) h  -- d = 4501: 5^2 | 2916649+1
    rw [show (2:ℕ) ^ 4501 = (2 ^ 200) ^ 22 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2916649 : 2916649 ∈ P := S2 2916649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2916649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2916649 g2916649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4513) h  -- d = 4513: 13^2 | 337+1
    rw [show (2:ℕ) ^ 4513 = (2 ^ 200) ^ 22 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 113 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g153443 : 153443 ∈ P := S2 153443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 153443 (by norm_num))
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 153443 g153443 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4547) h  -- d = 4547: 5 | 19+1, 359+1
    rw [show (2:ℕ) ^ 4547 = (2 ^ 200) ^ 22 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27283 : 27283 ∈ P := S2 27283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27283 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 27283 g27283 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4561) h  -- d = 4561: 5 | 29+1, 359+1
    rw [show (2:ℕ) ^ 4561 = (2 ^ 200) ^ 22 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g957811 : 957811 ∈ P := S2 957811 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 957811 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 957811 g957811 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 359 g359 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4571) h  -- d = 4571: 11 | 43+1, 109+1
    rw [show (2:ℕ) ^ 4571 = (2 ^ 200) ^ 22 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 171 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43 (by norm_num))
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4639) h  -- d = 4639: 83 | 8044027+1, 331+1
    rw [show (2:ℕ) ^ 4639 = (2 ^ 200) ^ 23 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8044027 : 8044027 ∈ P := S2 8044027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8044027 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 8044027 g8044027 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4643) h  -- d = 4643: 7 | 5417+1, 83+1
    rw [show (2:ℕ) ^ 4643 = (2 ^ 200) ^ 23 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g65003 : 65003 ∈ P := S2 65003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65003 (by norm_num))
    have g5417 : 5417 ∈ P := S1 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) 65003 g65003 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4647) h  -- d = 4647: 83 | 6971+1, 331+1
    rw [show (2:ℕ) ^ 4647 = (2 ^ 200) ^ 23 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g27883 : 27883 ∈ P := S2 27883 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27883 (by norm_num))
    have g6971 : 6971 ∈ P := S1 6971 (by norm_num) (by norm_num) (hnz (by norm_num)) 27883 g27883 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 6971 g6971 331 g331 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4657) h  -- d = 4657: 5^2 | 298049+1
    rw [show (2:ℕ) ^ 4657 = (2 ^ 200) ^ 23 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 57 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g298049 : 298049 ∈ P := S2 298049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 298049 g298049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4659) h  -- d = 4659: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 4659 = (2 ^ 200) ^ 23 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 59 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    have g37273 : 37273 ∈ P := S2 37273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37273 (by norm_num))
    have g18637 : 18637 ∈ P := S1 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) 37273 g37273 (by norm_num)
    have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 9319 g9319 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4663) h  -- d = 4663: 5 | 74609+1, 829+1
    rw [show (2:ℕ) ^ 4663 = (2 ^ 200) ^ 23 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 63 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74609 : 74609 ∈ P := S2 74609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74609 (by norm_num))
    have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 74609 g74609 829 g829 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4673) h  -- d = 4673: 5 | 869179+1, 19+1
    rw [show (2:ℕ) ^ 4673 = (2 ^ 200) ^ 23 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 73 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g869179 : 869179 ∈ P := S2 869179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869179 (by norm_num))
    have g3343 : 3343 ∈ P := S1 3343 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3343 g3343 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 869179 g869179 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4679) h  -- d = 4679: 5^2 | 56149+1
    rw [show (2:ℕ) ^ 4679 = (2 ^ 200) ^ 23 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g112297 : 112297 ∈ P := S2 112297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112297 (by norm_num))
    have g56149 : 56149 ∈ P := S1 56149 (by norm_num) (by norm_num) (hnz (by norm_num)) 112297 g112297 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 56149 g56149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4703) h  -- d = 4703: 17 | 28219+1, 67+1
    rw [show (2:ℕ) ^ 4703 = (2 ^ 200) ^ 23 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28219 : 28219 ∈ P := S2 28219 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28219 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28219 g28219 67 g67 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4741) h  -- d = 4741: 17 | 568921+1, 67+1
    rw [show (2:ℕ) ^ 4741 = (2 ^ 200) ^ 23 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g568921 : 568921 ∈ P := S2 568921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 568921 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 568921 g568921 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem hd2144ae_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4749) h  -- d = 4749: 11^2 | 37993+1
    rw [show (2:ℕ) ^ 4749 = (2 ^ 200) ^ 23 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37993 : 37993 ∈ P := S2 37993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37993 g37993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4783) h  -- d = 4783: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 4783 = (2 ^ 200) ^ 23 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g105227 : 105227 ∈ P := S2 105227 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105227 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 105227 g105227 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4791) h  -- d = 4791: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 4791 = (2 ^ 200) ^ 23 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 191 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g268297 : 268297 ∈ P := S2 268297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268297 (by norm_num))
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 268297 g268297 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4793) h  -- d = 4793: 17 | 9587+1, 67+1
    rw [show (2:ℕ) ^ 4793 = (2 ^ 200) ^ 23 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9587 : 9587 ∈ P := S2 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9587 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9587 g9587 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4801) h  -- d = 4801: 17 | 2237267+1, 67+1
    rw [show (2:ℕ) ^ 4801 = (2 ^ 200) ^ 24 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2237267 : 2237267 ∈ P := S2 2237267 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2237267 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2237267 g2237267 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4803) h  -- d = 4803: 5 | 89+1, 29+1
    rw [show (2:ℕ) ^ 4803 = (2 ^ 200) ^ 24 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 3 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3203 : 3203 ∈ P := S2 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3203 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    have g3957673 : 3957673 ∈ P := S2 3957673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3957673 (by norm_num))
    have g282691 : 282691 ∈ P := S1 282691 (by norm_num) (by norm_num) (hnz (by norm_num)) 3957673 g3957673 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 282691 g282691 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4813) h  -- d = 4813: 7 | 48131+1, 83+1
    rw [show (2:ℕ) ^ 4813 = (2 ^ 200) ^ 24 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48131 : 48131 ∈ P := S2 48131 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48131 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 48131 g48131 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4817) h  -- d = 4817: 7^2 | 125243+1
    rw [show (2:ℕ) ^ 4817 = (2 ^ 200) ^ 24 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 17 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g125243 : 125243 ∈ P := S2 125243 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125243 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 125243 g125243 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4821) h  -- d = 4821: 67 | 3^11+1, 2411+1
    rw [show (2:ℕ) ^ 4821 = (2 ^ 200) ^ 24 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 21 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9643 : 9643 ∈ P := S2 9643 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9643 (by norm_num))
    have g2411 : 2411 ∈ P := S1 2411 (by norm_num) (by norm_num) (hnz (by norm_num)) 9643 g9643 (by norm_num)
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 2411 g2411 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4877) h  -- d = 4877: 17 | 17332859+1, 67+1
    rw [show (2:ℕ) ^ 4877 = (2 ^ 200) ^ 24 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17332859 : 17332859 ∈ P := S2 17332859 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17332859 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17332859 g17332859 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4889) h  -- d = 4889: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 4889 = (2 ^ 200) ^ 24 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 89 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39113 : 39113 ∈ P := S2 39113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39113 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 39113 g39113 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4919) h  -- d = 4919: 17 | 304979+1, 67+1
    rw [show (2:ℕ) ^ 4919 = (2 ^ 200) ^ 24 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g304979 : 304979 ∈ P := S2 304979 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304979 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 304979 g304979 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4933) h  -- d = 4933: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 4933 = (2 ^ 200) ^ 24 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404507 : 404507 ∈ P := S2 404507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404507 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 404507 g404507 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4943) h  -- d = 4943: 5^2 | 206399+1
    rw [show (2:ℕ) ^ 4943 = (2 ^ 200) ^ 24 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 143 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35500627 : 35500627 ∈ P := S2 35500627 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35500627 (by norm_num))
    have g206399 : 206399 ∈ P := S1 206399 (by norm_num) (by norm_num) (hnz (by norm_num)) 35500627 g35500627 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 206399 g206399 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4951) h  -- d = 4951: 7 | 22418129+1, 83+1
    rw [show (2:ℕ) ^ 4951 = (2 ^ 200) ^ 24 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 151 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22418129 : 22418129 ∈ P := S2 22418129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22418129 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22418129 g22418129 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4957) h  -- d = 4957: 7 | 198281+1, 83+1
    rw [show (2:ℕ) ^ 4957 = (2 ^ 200) ^ 24 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 157 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g198281 : 198281 ∈ P := S2 198281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 198281 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 198281 g198281 83 g83 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 4979) h  -- d = 4979: 5^2 | 349+1
    rw [show (2:ℕ) ^ 4979 = (2 ^ 200) ^ 24 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g149371 : 149371 ∈ P := S2 149371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149371 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 149371 g149371 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5011) h  -- d = 5011: 13^2 | 337+1
    rw [show (2:ℕ) ^ 5011 = (2 ^ 200) ^ 25 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 11 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g230507 : 230507 ∈ P := S2 230507 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 230507 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 230507 g230507 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5027) h  -- d = 5027: 17 | 70379+1, 67+1
    rw [show (2:ℕ) ^ 5027 = (2 ^ 200) ^ 25 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 27 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g70379 : 70379 ∈ P := S2 70379 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70379 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 70379 g70379 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5033) h  -- d = 5033: 7 | 839+1, 41+1
    rw [show (2:ℕ) ^ 5033 = (2 ^ 200) ^ 25 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10067 : 10067 ∈ P := S2 10067 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10067 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 10067 g10067 (by norm_num)
    have g372443 : 372443 ∈ P := S2 372443 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 372443 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 372443 g372443 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5039) h  -- d = 5039: 5 | 3789329+1, 19+1
    rw [show (2:ℕ) ^ 5039 = (2 ^ 200) ^ 25 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 39 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3789329 : 3789329 ∈ P := S2 3789329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3789329 (by norm_num))
    have g126311 : 126311 ∈ P := S1 126311 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 126311 g126311 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3789329 g3789329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5067) h  -- d = 5067: 5 | 19+1, 29+1
    rw [show (2:ℕ) ^ 5067 = (2 ^ 200) ^ 25 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 67 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19 (by norm_num))
    have g30403 : 30403 ∈ P := S2 30403 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30403 (by norm_num))
    have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 30403 g30403 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5081) h  -- d = 5081: 11^2 | 10163+1
    rw [show (2:ℕ) ^ 5081 = (2 ^ 200) ^ 25 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 81 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10163 : 10163 ∈ P := S2 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10163 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10163 g10163 (by norm_num)

theorem hd2144ae_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213, 5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5147) h  -- d = 5147: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 5147 = (2 ^ 200) ^ 25 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 147 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41177 : 41177 ∈ P := S2 41177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41177 (by norm_num))
    have g6863 : 6863 ∈ P := S1 6863 (by norm_num) (by norm_num) (hnz (by norm_num)) 41177 g41177 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6863 g6863 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5165) h  -- d = 5165: 7 | 10331+1, 41+1
    rw [show (2:ℕ) ^ 5165 = (2 ^ 200) ^ 25 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 165 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10331 : 10331 ∈ P := S2 10331 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10331 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331 g10331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10331 g10331 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5167) h  -- d = 5167: 7 | 433+1, 83+1
    rw [show (2:ℕ) ^ 5167 = (2 ^ 200) ^ 25 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 167 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g651043 : 651043 ∈ P := S2 651043 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 651043 (by norm_num))
    have g3463 : 3463 ∈ P := S1 3463 (by norm_num) (by norm_num) (hnz (by norm_num)) 651043 g651043 (by norm_num)
    have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 3463 g3463 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 433 g433 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5169) h  -- d = 5169: 7 | 6533617+1, 13+1
    rw [show (2:ℕ) ^ 5169 = (2 ^ 200) ^ 25 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6533617 : 6533617 ∈ P := S2 6533617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6533617 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 6533617 g6533617 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6533617 g6533617 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5189) h  -- d = 5189: 17 | 67+1, 7207+1
    rw [show (2:ℕ) ^ 5189 = (2 ^ 200) ^ 25 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g259451 : 259451 ∈ P := S2 259451 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259451 (by norm_num))
    have g7207 : 7207 ∈ P := S1 7207 (by norm_num) (by norm_num) (hnz (by norm_num)) 259451 g259451 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 7207 g7207 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5197) h  -- d = 5197: 7^2 | 97+1
    rw [show (2:ℕ) ^ 5197 = (2 ^ 200) ^ 25 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 197 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2213923 : 2213923 ∈ P := S2 2213923 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2213923 (by norm_num))
    have g553481 : 553481 ∈ P := S1 553481 (by norm_num) (by norm_num) (hnz (by norm_num)) 2213923 g2213923 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 553481 g553481 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5209) h  -- d = 5209: 31 | 929+1, 61+1
    rw [show (2:ℕ) ^ 5209 = (2 ^ 200) ^ 26 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 9 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9970027 : 9970027 ∈ P := S2 9970027 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9970027 (by norm_num))
    have g929 : 929 ∈ P := S1 929 (by norm_num) (by norm_num) (hnz (by norm_num)) 9970027 g9970027 (by norm_num)
    have g2683 : 2683 ∈ P := S1 2683 (by norm_num) (by norm_num) (hnz (by norm_num)) 9970027 g9970027 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 2683 g2683 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 929 g929 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5213) h  -- d = 5213: 5 | 79+1, 19+1
    rw [show (2:ℕ) ^ 5213 = (2 ^ 200) ^ 26 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10427 : 10427 ∈ P := S2 10427 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10427 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 10427 g10427 (by norm_num)
    have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2731 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5279) h  -- d = 5279: 7 | 950221+1, 13+1
    rw [show (2:ℕ) ^ 5279 = (2 ^ 200) ^ 26 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1900441 : 1900441 ∈ P := S2 1900441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1900441 (by norm_num))
    have g950221 : 950221 ∈ P := S1 950221 (by norm_num) (by norm_num) (hnz (by norm_num)) 1900441 g1900441 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 950221 g950221 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5303) h  -- d = 5303: 7 | 19739+1, 83+1
    rw [show (2:ℕ) ^ 5303 = (2 ^ 200) ^ 26 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710603 : 710603 ∈ P := S2 710603 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710603 (by norm_num))
    have g19739 : 19739 ∈ P := S1 19739 (by norm_num) (by norm_num) (hnz (by norm_num)) 710603 g710603 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 19739 g19739 83 g83 (by norm_num) (by norm_num)) (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5317) h  -- d = 5317: 5 | 180779+1, 19+1
    rw [show (2:ℕ) ^ 5317 = (2 ^ 200) ^ 26 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 117 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g180779 : 180779 ∈ P := S2 180779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 180779 (by norm_num))
    have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2731 (by norm_num))
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 180779 g180779 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5331) h  -- d = 5331: 7 | 41+1, 83+1
    rw [show (2:ℕ) ^ 5331 = (2 ^ 200) ^ 26 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5160409 : 5160409 ∈ P := S2 5160409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5160409 (by norm_num))
    have g491 : 491 ∈ P := S1 491 (by norm_num) (by norm_num) (hnz (by norm_num)) 5160409 g5160409 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 491 g491 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5333) h  -- d = 5333: 7 | 10667+1, 83+1
    rw [show (2:ℕ) ^ 5333 = (2 ^ 200) ^ 26 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 133 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10667 : 10667 ∈ P := S2 10667 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10667 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10667 g10667 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5345) h  -- d = 5345: 11 | 2^5345+1, 10691+1
    rw [show (2:ℕ) ^ 5345 = (2 ^ 200) ^ 26 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 145 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10691 : 10691 ∈ P := S2 10691 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10691 (by norm_num))
    exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11 (by norm_num)) 10691 g10691 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5349) h  -- d = 5349: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 5349 = (2 ^ 200) ^ 26 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 149 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42793 : 42793 ∈ P := S2 42793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42793 (by norm_num))
    have g21397 : 21397 ∈ P := S1 21397 (by norm_num) (by norm_num) (hnz (by norm_num)) 42793 g42793 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21397 g21397 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5361) h  -- d = 5361: 7 | 10723+1, 83+1
    rw [show (2:ℕ) ^ 5361 = (2 ^ 200) ^ 26 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 161 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10723 : 10723 ∈ P := S2 10723 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10723 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10723 g10723 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5381) h  -- d = 5381: 5^2 | 43049+1
    rw [show (2:ℕ) ^ 5381 = (2 ^ 200) ^ 26 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 181 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g43049 : 43049 ∈ P := S2 43049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43049 g43049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5387) h  -- d = 5387: 7 | 8048179+1, 83+1
    rw [show (2:ℕ) ^ 5387 = (2 ^ 200) ^ 26 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 187 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8048179 : 8048179 ∈ P := S2 8048179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8048179 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8048179 g8048179 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5393) h  -- d = 5393: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 5393 = (2 ^ 200) ^ 26 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 193 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5738153 : 5738153 ∈ P := S2 5738153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5738153 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5738153 g5738153 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5399) h  -- d = 5399: 17 | 67+1, 40493+1
    rw [show (2:ℕ) ^ 5399 = (2 ^ 200) ^ 26 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 199 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g161971 : 161971 ∈ P := S2 161971 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 161971 (by norm_num))
    have g40493 : 40493 ∈ P := S1 40493 (by norm_num) (by norm_num) (hnz (by norm_num)) 161971 g161971 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 40493 g40493 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5401) h  -- d = 5401: 5 | 475289+1, 907369+1
    rw [show (2:ℕ) ^ 5401 = (2 ^ 200) ^ 27 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g475289 : 475289 ∈ P := S2 475289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 475289 (by norm_num))
    have g907369 : 907369 ∈ P := S2 907369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 907369 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 475289 g475289 907369 g907369 (by norm_num) (by norm_num)) (by norm_num)

theorem hd2144ae_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5407) h  -- d = 5407: 5 | 439+1, 739+1
    rw [show (2:ℕ) ^ 5407 = (2 ^ 200) ^ 27 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 7 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g648841 : 648841 ∈ P := S2 648841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648841 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 648841 g648841 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 739 g739 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5433) h  -- d = 5433: 13 | 10867+1, 103+1
    rw [show (2:ℕ) ^ 5433 = (2 ^ 200) ^ 27 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 33 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10867 : 10867 ∈ P := S2 10867 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10867 (by norm_num))
    have g391177 : 391177 ∈ P := S2 391177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 391177 (by norm_num))
    have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 391177 g391177 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10867 g10867 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5441) h  -- d = 5441: 5 | 89+1, 79+1
    rw [show (2:ℕ) ^ 5441 = (2 ^ 200) ^ 27 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 41 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7182121 : 7182121 ∈ P := S2 7182121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7182121 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 7182121 g7182121 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 7182121 g7182121 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5455) h  -- d = 5455: 17 | 654601+1, 67+1
    rw [show (2:ℕ) ^ 5455 = (2 ^ 200) ^ 27 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 55 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g654601 : 654601 ∈ P := S2 654601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 654601 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 654601 g654601 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5493) h  -- d = 5493: 67 | 3^11+1, 10987+1
    rw [show (2:ℕ) ^ 5493 = (2 ^ 200) ^ 27 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 93 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10987 : 10987 ∈ P := S2 10987 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10987 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 10987 g10987 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5501) h  -- d = 5501: 7 | 11003+1, 83+1
    rw [show (2:ℕ) ^ 5501 = (2 ^ 200) ^ 27 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 101 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11003 : 11003 ∈ P := S2 11003 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11003 (by norm_num))
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11003 g11003 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5507) h  -- d = 5507: 7^2 | 442763+1
    rw [show (2:ℕ) ^ 5507 = (2 ^ 200) ^ 27 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 107 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8855257 : 8855257 ∈ P := S2 8855257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8855257 (by norm_num))
    have g4427629 : 4427629 ∈ P := S1 4427629 (by norm_num) (by norm_num) (hnz (by norm_num)) 8855257 g8855257 (by norm_num)
    have g442763 : 442763 ∈ P := S1 442763 (by norm_num) (by norm_num) (hnz (by norm_num)) 4427629 g4427629 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 442763 g442763 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5519) h  -- d = 5519: 17 | 67+1, 271+1
    rw [show (2:ℕ) ^ 5519 = (2 ^ 200) ^ 27 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 119 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g573977 : 573977 ∈ P := S2 573977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573977 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 573977 g573977 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 271 g271 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5531) h  -- d = 5531: 13 | 103+1, 571+1
    rw [show (2:ℕ) ^ 5531 = (2 ^ 200) ^ 27 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3528779 : 3528779 ∈ P := S2 3528779 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3528779 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 3528779 g3528779 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 571 g571 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5541) h  -- d = 5541: 17 | 11083+1, 67+1
    rw [show (2:ℕ) ^ 5541 = (2 ^ 200) ^ 27 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 141 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11083 : 11083 ∈ P := S2 11083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11083 (by norm_num))
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11083 g11083 67 g67 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5569) h  -- d = 5569: 7 | 133657+1, 9547+1
    rw [show (2:ℕ) ^ 5569 = (2 ^ 200) ^ 27 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 169 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g133657 : 133657 ∈ P := S2 133657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133657 (by norm_num))
    have g9547 : 9547 ∈ P := S1 9547 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 133657 g133657 9547 g9547 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5583) h  -- d = 5583: 5 | 89329+1, 1489+1
    rw [show (2:ℕ) ^ 5583 = (2 ^ 200) ^ 27 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89329 : 89329 ∈ P := S2 89329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89329 (by norm_num))
    have g8933 : 8933 ∈ P := S1 8933 (by norm_num) (by norm_num) (hnz (by norm_num)) 89329 g89329 (by norm_num)
    have g1489 : 1489 ∈ P := S1 1489 (by norm_num) (by norm_num) (hnz (by norm_num)) 8933 g8933 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89329 g89329 1489 g1489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5585) h  -- d = 5585: 7^2 | 11171+1
    rw [show (2:ℕ) ^ 5585 = (2 ^ 200) ^ 27 * 2 ^ 185 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 185 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11171 : 11171 ∈ P := S2 11171 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11171 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11171 g11171 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5619) h  -- d = 5619: 17 | 67+1, 883+1
    rw [show (2:ℕ) ^ 5619 = (2 ^ 200) ^ 28 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 19 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g123619 : 123619 ∈ P := S2 123619 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 123619 (by norm_num))
    have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 123619 g123619 (by norm_num)
    exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 883 g883 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5647) h  -- d = 5647: 37^2 | 90353+1
    rw [show (2:ℕ) ^ 5647 = (2 ^ 200) ^ 28 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 47 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90353 : 90353 ∈ P := S2 90353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90353 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90353 g90353 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5731) h  -- d = 5731: 11 | 501203+1, 43+1
    rw [show (2:ℕ) ^ 5731 = (2 ^ 200) ^ 28 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 131 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g501203 : 501203 ∈ P := S2 501203 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501203 (by norm_num))
    have g1272283 : 1272283 ∈ P := S2 1272283 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1272283 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 1272283 g1272283 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 501203 g501203 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5737) h  -- d = 5737: 5^2 | 9199+1
    rw [show (2:ℕ) ^ 5737 = (2 ^ 200) ^ 28 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 137 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1067083 : 1067083 ∈ P := S2 1067083 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1067083 (by norm_num))
    have g9199 : 9199 ∈ P := S1 9199 (by norm_num) (by norm_num) (hnz (by norm_num)) 1067083 g1067083 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9199 g9199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5739) h  -- d = 5739: 5 | 29+1, 1979+1
    rw [show (2:ℕ) ^ 5739 = (2 ^ 200) ^ 28 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 139 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g229561 : 229561 ∈ P := S2 229561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229561 (by norm_num))
    have g114781 : 114781 ∈ P := S1 114781 (by norm_num) (by norm_num) (hnz (by norm_num)) 229561 g229561 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 114781 g114781 (by norm_num)
    have g1979 : 1979 ∈ P := S1 1979 (by norm_num) (by norm_num) (hnz (by norm_num)) 114781 g114781 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 1979 g1979 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5759) h  -- d = 5759: 31 | 48731+1, 61+1
    rw [show (2:ℕ) ^ 5759 = (2 ^ 200) ^ 28 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 159 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48731 : 48731 ∈ P := S2 48731 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48731 (by norm_num))
    have g46073 : 46073 ∈ P := S2 46073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46073 (by norm_num))
    have g1097 : 1097 ∈ P := S1 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) 46073 g46073 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 48731 g48731 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5779) h  -- d = 5779: 661 | 3^11+1, 404531+1
    rw [show (2:ℕ) ^ 5779 = (2 ^ 200) ^ 28 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 179 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g404531 : 404531 ∈ P := S2 404531 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 404531 (by norm_num))
    exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 404531 g404531 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5783) h  -- d = 5783: 7 | 13+1, 83+1
    rw [show (2:ℕ) ^ 5783 = (2 ^ 200) ^ 28 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 183 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80963 : 80963 ∈ P := S2 80963 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80963 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 80963 g80963 (by norm_num)
    have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5789) h  -- d = 5789: 5 | 11579+1, 1111489+1
    rw [show (2:ℕ) ^ 5789 = (2 ^ 200) ^ 28 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 189 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11579 : 11579 ∈ P := S2 11579 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11579 (by norm_num))
    have g2222977 : 2222977 ∈ P := S2 2222977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2222977 (by norm_num))
    have g1111489 : 1111489 ∈ P := S1 1111489 (by norm_num) (by norm_num) (hnz (by norm_num)) 2222977 g2222977 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11579 g11579 1111489 g1111489 (by norm_num) (by norm_num)) (by norm_num)

theorem hd2144ae_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5801) h  -- d = 5801: 661 | 3^11+1, 16115179+1
    rw [show (2:ℕ) ^ 5801 = (2 ^ 200) ^ 29 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16115179 : 16115179 ∈ P := S2 16115179 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16115179 (by norm_num))
    exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 16115179 g16115179 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5813) h  -- d = 5813: 67 | 3^11+1, 244147+1
    rw [show (2:ℕ) ^ 5813 = (2 ^ 200) ^ 29 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 13 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g244147 : 244147 ∈ P := S2 244147 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244147 (by norm_num))
    exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 244147 g244147 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5843) h  -- d = 5843: 5 | 35059+1, 439+1
    rw [show (2:ℕ) ^ 5843 = (2 ^ 200) ^ 29 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 43 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35059 : 35059 ∈ P := S2 35059 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35059 (by norm_num))
    have g1753 : 1753 ∈ P := S1 1753 (by norm_num) (by norm_num) (hnz (by norm_num)) 35059 g35059 (by norm_num)
    have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753 g1753 (by norm_num)
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35059 g35059 439 g439 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5849) h  -- d = 5849: 5^2 | 11699+1
    rw [show (2:ℕ) ^ 5849 = (2 ^ 200) ^ 29 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 49 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11699 : 11699 ∈ P := S2 11699 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11699 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11699 g11699 (by norm_num)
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
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5869) h  -- d = 5869: 5 | 1709+1, 19+1
    rw [show (2:ℕ) ^ 5869 = (2 ^ 200) ^ 29 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4190467 : 4190467 ∈ P := S2 4190467 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4190467 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 4190467 g4190467 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5877) h  -- d = 5877: 5 | 19+1, 109+1
    rw [show (2:ℕ) ^ 5877 = (2 ^ 200) ^ 29 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 77 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19 (by norm_num))
    have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1307 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 109 g109 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5879) h  -- d = 5879: 7 | 423289+1, 6047+1
    rw [show (2:ℕ) ^ 5879 = (2 ^ 200) ^ 29 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 79 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g423289 : 423289 ∈ P := S2 423289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 423289 (by norm_num))
    have g6047 : 6047 ∈ P := S1 6047 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 423289 g423289 6047 g6047 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 5903) h  -- d = 5903: 5 | 89+1, 19+1
    rw [show (2:ℕ) ^ 5903 = (2 ^ 200) ^ 29 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 103 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8689217 : 8689217 ∈ P := S2 8689217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8689217 (by norm_num))
    have g1448203 : 1448203 ∈ P := S1 1448203 (by norm_num) (by norm_num) (hnz (by norm_num)) 8689217 g8689217 (by norm_num)
    have g362051 : 362051 ∈ P := S1 362051 (by norm_num) (by norm_num) (hnz (by norm_num)) 1448203 g1448203 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 362051 g362051 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 362051 g362051 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (by norm_num) (by norm_num)) (by norm_num)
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

theorem hd2144ae_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ (({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489} : Finset ℕ) ∪
      ({3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803} : Finset ℕ) ∪
      ({3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113} : Finset ℕ) ∪
      ({4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413} : Finset ℕ) ∪
      ({4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4741} : Finset ℕ) ∪
      ({4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081} : Finset ℕ) ∪
      ({5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213, 5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401} : Finset ℕ) ∪
      ({5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} : Finset ℕ) ∪
      ({5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact hd2144ae_c0 hP h3P E d h
  · exact hd2144ae_c1 hP h3P E d h
  · exact hd2144ae_c2 hP h3P E d h
  · exact hd2144ae_c3 hP h3P E d h
  · exact hd2144ae_c4 hP h3P E d h
  · exact hd2144ae_c5 hP h3P E d h
  · exact hd2144ae_c6 hP h3P E d h
  · exact hd2144ae_c7 hP h3P E d h
  · exact hd2144ae_c8 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 b9 => ?_⟩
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
  have t1 := hd2144ae_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647} ∪
      {3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113, 4139, 4143, 4145, 4151, 4157} ∪
      {4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673} ∪
      {4679, 4703, 4723, 4729, 4741, 4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213} ∪
      {5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} ∪
      {5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ),
      1 * k ∈ (({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489} : Finset ℕ) ∪
      ({3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647, 3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803} : Finset ℕ) ∪
      ({3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113} : Finset ℕ) ∪
      ({4139, 4143, 4145, 4151, 4157, 4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413} : Finset ℕ) ∪
      ({4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673, 4679, 4703, 4723, 4729, 4741} : Finset ℕ) ∪
      ({4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081} : Finset ℕ) ∪
      ({5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213, 5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401} : Finset ℕ) ∪
      ({5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} : Finset ℕ) ∪
      ({5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({3217, 3221, 3241, 3253, 3265, 3273, 3307, 3323, 3329, 3331, 3347, 3361, 3365, 3369, 3371, 3373, 3389, 3413, 3421, 3437, 3443, 3447, 3449, 3457, 3489, 3491, 3505, 3511, 3521, 3523, 3533, 3545, 3547, 3581, 3583, 3593, 3609, 3631, 3643, 3647} ∪
      {3659, 3665, 3671, 3673, 3691, 3709, 3727, 3761, 3769, 3803, 3821, 3863, 3877, 3881, 3903, 3917, 3919, 3923, 3929, 3947, 3963, 3989, 4001, 4007, 4013, 4019, 4027, 4043, 4049, 4051, 4073, 4079, 4099, 4111, 4113, 4139, 4143, 4145, 4151, 4157} ∪
      {4177, 4193, 4195, 4201, 4213, 4229, 4259, 4269, 4271, 4273, 4285, 4287, 4327, 4341, 4349, 4357, 4373, 4391, 4409, 4413, 4421, 4441, 4451, 4463, 4467, 4481, 4483, 4499, 4501, 4513, 4547, 4561, 4571, 4639, 4643, 4647, 4657, 4659, 4663, 4673} ∪
      {4679, 4703, 4723, 4729, 4741, 4749, 4783, 4791, 4793, 4801, 4803, 4813, 4817, 4821, 4877, 4889, 4919, 4933, 4943, 4951, 4957, 4963, 4971, 4979, 5011, 5027, 5033, 5039, 5067, 5081, 5091, 5113, 5147, 5165, 5167, 5169, 5189, 5197, 5209, 5213} ∪
      {5279, 5303, 5305, 5309, 5317, 5331, 5333, 5345, 5349, 5361, 5381, 5387, 5393, 5399, 5401, 5407, 5433, 5441, 5455, 5493, 5501, 5507, 5519, 5531, 5541, 5569, 5583, 5585, 5619, 5647, 5659, 5669, 5703, 5731, 5737, 5739, 5759, 5779, 5783, 5789} ∪
      {5791, 5793, 5801, 5813, 5827, 5839, 5843, 5849, 5853, 5867, 5869, 5877, 5879, 5903, 5939, 5991} : Finset ℕ),
      padicValNat 2 n % (2 * k) ≠ 1 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (1 * k) = 2 * k by ring] at this
  by_cases hc : padicValNat 2 n % 818 = 409
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H4_R1_H2_R1
