import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, a = padicValNat 2 n = 4 mod 8, a >= 292, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 596 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^19 + 1) prod (p + 1) = 2^(a+1) 3^19 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. The new classes d = 4k beyond the parent's range
-- 400 are listed as k in the hypotheses below (a mod 8k <> 4k).
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   gaa25932_sieve: a is no odd multiple of any of 137 new values d = 4 mod 8, 47764 <= d <= 64348,
--   none of them an odd multiple of a class d <= 400 excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^19 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in a prime with two sources (90), a prime dividing both 2^d+1 and some p+1 (16), a square dividing some p+1 (31).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 1192 = 596.   H2 (OPEN): a mod 1192 <> 596.
-- Both keep all parent conditions except the parent's list of k (classes 4k up to 47708), which is dropped
-- to make room: those classes follow from the other conditions by the parent file's sieve (vc2_sieve),
-- so a proof of H1 or H2 can recover them with no hypothesis. The new classes below are disjoint from them.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1192 = 596.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1192 = 596 →
    (∀ k ∈ ({11941, 11959, 11971, 12007, 12011, 12043, 12113, 12119, 12149, 12157, 12203, 12227, 12263, 12301, 12373, 12413, 12437, 12457, 12473, 12511, 12517, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973} ∪
      {13007, 13009, 13033, 13037, 13063, 13121, 13127, 13147, 13151, 13183, 13187, 13217, 13267, 13309, 13327, 13337, 13339, 13451, 13463, 13679, 13687, 13693, 13711, 13757, 13841, 13913, 13921, 13943, 13963, 14011, 14057, 14081, 14143, 14173, 14207, 14221, 14347, 14369, 14387, 14389} ∪
      {14407, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14563, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827, 14867, 14947, 14957, 15013, 15121, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15413, 15451, 15461, 15511, 15527} ∪
      {15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15797, 15817, 15887, 15919, 15959, 15973, 16033, 16087} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 1112 ≠ 556 →
    padicValNat 2 n % 1048 ≠ 524 →
    padicValNat 2 n % 808 = 404 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 4 →
      (q = 73 ∨ 101 ≤ q) ∧ q ∉ ({103, 107, 113, 127, 137, 151, 163, 179, 181, 197, 223, 227, 233, 269, 271, 277} : Finset ℕ)) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ p : ℕ, p.Prime → p < 150 → p ∣ n → p ∈ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 53, 71, 107, 127, 131} : Finset ℕ)) →
    47 ∣ n →
    53 ∣ n →
    (71 ∣ n ∨ 107 ∣ n ∨ 127 ∣ n) →
    ¬ (71 ∣ n ∧ 107 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1192 <> 596.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 8 = 4 →
    292 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 4, 269, 292, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 1192 ≠ 596 →
    (∀ k ∈ ({11941, 11959, 11971, 12007, 12011, 12043, 12113, 12119, 12149, 12157, 12203, 12227, 12263, 12301, 12373, 12413, 12437, 12457, 12473, 12511, 12517, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973} ∪
      {13007, 13009, 13033, 13037, 13063, 13121, 13127, 13147, 13151, 13183, 13187, 13217, 13267, 13309, 13327, 13337, 13339, 13451, 13463, 13679, 13687, 13693, 13711, 13757, 13841, 13913, 13921, 13943, 13963, 14011, 14057, 14081, 14143, 14173, 14207, 14221, 14347, 14369, 14387, 14389} ∪
      {14407, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14563, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827, 14867, 14947, 14957, 15013, 15121, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15413, 15451, 15461, 15511, 15527} ∪
      {15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15797, 15817, 15887, 15919, 15959, 15973, 16033, 16087} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n % 1112 ≠ 556 →
    padicValNat 2 n % 1048 ≠ 524 →
    padicValNat 2 n % 808 = 404 →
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

theorem gaa25932_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({47764, 47836, 47884, 48028, 48044, 48172, 48452, 48476, 48596, 48628, 48812, 48908, 49052, 49204, 49492, 49652, 49748, 49828, 49892, 50044, 50068, 50108, 50188, 50212, 50444} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47764) h  -- d = 47764: 5^2 | 4549+1
    rw [show (2:ℕ) ^ 47764 = (2 ^ 200) ^ 238 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g191057 : 191057 ∈ P := S2 191057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 191057 (by norm_num))
    have g4549 : 4549 ∈ P := S1 4549 (by norm_num) (by norm_num) (hnz (by norm_num)) 191057 g191057 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4549 g4549 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47836) h  -- d = 47836: 23 | 574033+1, 2851+1
    rw [show (2:ℕ) ^ 47836 = (2 ^ 200) ^ 239 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g574033 : 574033 ∈ P := S2 574033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 574033 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 574033 g574033 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 47884) h  -- d = 47884: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 47884 = (2 ^ 200) ^ 239 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g191537 : 191537 ∈ P := S2 191537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 191537 (by norm_num))
    have g3547 : 3547 ∈ P := S1 3547 (by norm_num) (by norm_num) (hnz (by norm_num)) 191537 g191537 (by norm_num)
    have g887 : 887 ∈ P := S1 887 (by norm_num) (by norm_num) (hnz (by norm_num)) 3547 g3547 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 887 g887 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48028) h  -- d = 48028: 13 | 192113+1, 389+1
    rw [show (2:ℕ) ^ 48028 = (2 ^ 200) ^ 240 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g192113 : 192113 ∈ P := S2 192113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 192113 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 192113 g192113 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48044) h  -- d = 48044: 17 | 2^48044+1, 4035697+1
    rw [show (2:ℕ) ^ 48044 = (2 ^ 200) ^ 240 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4035697 : 4035697 ∈ P := S2 4035697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4035697 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 4035697 g4035697 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48172) h  -- d = 48172: 11 | 1734193+1, 131+1
    rw [show (2:ℕ) ^ 48172 = (2 ^ 200) ^ 240 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1734193 : 1734193 ∈ P := S2 1734193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1734193 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1734193 g1734193 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48452) h  -- d = 48452: 17 | 2^48452+1, 271+1
    rw [show (2:ℕ) ^ 48452 = (2 ^ 200) ^ 242 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24419809 : 24419809 ∈ P := S2 24419809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24419809 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 24419809 g24419809 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48476) h  -- d = 48476: 11 | 131+1, 43+1
    rw [show (2:ℕ) ^ 48476 = (2 ^ 200) ^ 242 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1745137 : 1745137 ∈ P := S2 1745137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1745137 (by norm_num))
    have g11953 : 11953 ∈ P := S1 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) 1745137 g1745137 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48596) h  -- d = 48596: 7 | 971921+1, 13+1
    rw [show (2:ℕ) ^ 48596 = (2 ^ 200) ^ 242 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g971921 : 971921 ∈ P := S2 971921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 971921 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 971921 g971921 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48628) h  -- d = 48628: 5^2 | 778049+1
    rw [show (2:ℕ) ^ 48628 = (2 ^ 200) ^ 243 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g778049 : 778049 ∈ P := S2 778049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 778049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 778049 g778049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48812) h  -- d = 48812: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 48812 = (2 ^ 200) ^ 244 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g17962817 : 17962817 ∈ P := S2 17962817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17962817 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 17962817 g17962817 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 48908) h  -- d = 48908: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 48908 = (2 ^ 200) ^ 244 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g14672401 : 14672401 ∈ P := S2 14672401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14672401 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 14672401 g14672401 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49052) h  -- d = 49052: 7 | 2943121+1, 13+1
    rw [show (2:ℕ) ^ 49052 = (2 ^ 200) ^ 245 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 245 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2943121 : 2943121 ∈ P := S2 2943121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2943121 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2943121 g2943121 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2943121 g2943121 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49204) h  -- d = 49204: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 49204 = (2 ^ 200) ^ 246 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1180897 : 1180897 ∈ P := S2 1180897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1180897 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 1180897 g1180897 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49492) h  -- d = 49492: 5^2 | 6599+1
    rw [show (2:ℕ) ^ 49492 = (2 ^ 200) ^ 247 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197969 : 197969 ∈ P := S2 197969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197969 (by norm_num))
    have g6599 : 6599 ∈ P := S1 6599 (by norm_num) (by norm_num) (hnz (by norm_num)) 197969 g197969 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6599 g6599 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49652) h  -- d = 49652: 31 | 2851+1, 8937361+1
    rw [show (2:ℕ) ^ 49652 = (2 ^ 200) ^ 248 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g17874721 : 17874721 ∈ P := S2 17874721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17874721 (by norm_num))
    have g8937361 : 8937361 ∈ P := S1 8937361 (by norm_num) (by norm_num) (hnz (by norm_num)) 17874721 g17874721 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 8937361 g8937361 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49748) h  -- d = 49748: 5^2 | 199+1
    rw [show (2:ℕ) ^ 49748 = (2 ^ 200) ^ 248 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9949601 : 9949601 ∈ P := S2 9949601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9949601 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 9949601 g9949601 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49828) h  -- d = 49828: 13 | 3691+1, 389+1
    rw [show (2:ℕ) ^ 49828 = (2 ^ 200) ^ 249 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g199313 : 199313 ∈ P := S2 199313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199313 (by norm_num))
    have g3691 : 3691 ∈ P := S1 3691 (by norm_num) (by norm_num) (hnz (by norm_num)) 199313 g199313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3691 g3691 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 49892) h  -- d = 49892: 11 | 131+1, 16631+1
    rw [show (2:ℕ) ^ 49892 = (2 ^ 200) ^ 249 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g399137 : 399137 ∈ P := S2 399137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 399137 (by norm_num))
    have g66523 : 66523 ∈ P := S1 66523 (by norm_num) (by norm_num) (hnz (by norm_num)) 399137 g399137 (by norm_num)
    have g16631 : 16631 ∈ P := S1 16631 (by norm_num) (by norm_num) (hnz (by norm_num)) 66523 g66523 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 16631 g16631 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50044) h  -- d = 50044: 13^2 | 337+1
    rw [show (2:ℕ) ^ 50044 = (2 ^ 200) ^ 250 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g200177 : 200177 ∈ P := S2 200177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200177 (by norm_num))
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 200177 g200177 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50068) h  -- d = 50068: 5 | 29+1, 389+1
    rw [show (2:ℕ) ^ 50068 = (2 ^ 200) ^ 250 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g200273 : 200273 ∈ P := S2 200273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 200273 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 200273 g200273 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50108) h  -- d = 50108: 11 | 10622897+1, 131+1
    rw [show (2:ℕ) ^ 50108 = (2 ^ 200) ^ 250 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10622897 : 10622897 ∈ P := S2 10622897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10622897 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10622897 g10622897 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50188) h  -- d = 50188: 19 | 11643617+1, 14591+1
    rw [show (2:ℕ) ^ 50188 = (2 ^ 200) ^ 250 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11643617 : 11643617 ∈ P := S2 11643617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11643617 (by norm_num))
    have g14591 : 14591 ∈ P := S1 14591 (by norm_num) (by norm_num) (hnz (by norm_num)) 11643617 g11643617 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 11643617 g11643617 14591 g14591 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50212) h  -- d = 50212: 17 | 2^50212+1, 2008481+1
    rw [show (2:ℕ) ^ 50212 = (2 ^ 200) ^ 251 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2008481 : 2008481 ∈ P := S2 2008481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2008481 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2008481 g2008481 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50444) h  -- d = 50444: 7^2 | 6658609+1
    rw [show (2:ℕ) ^ 50444 = (2 ^ 200) ^ 252 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6658609 : 6658609 ∈ P := S2 6658609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6658609 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6658609 g6658609 (by norm_num)

theorem gaa25932_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412, 51596, 51868, 51892, 52028, 52036, 52132, 52148, 52252, 52484, 52508, 52588, 52604, 52732} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50452) h  -- d = 50452: 31^2 | 201809+1
    rw [show (2:ℕ) ^ 50452 = (2 ^ 200) ^ 252 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201809 : 201809 ∈ P := S2 201809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201809 (by norm_num))
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 201809 g201809 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50612) h  -- d = 50612: 7^2 | 1012241+1
    rw [show (2:ℕ) ^ 50612 = (2 ^ 200) ^ 253 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1012241 : 1012241 ∈ P := S2 1012241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1012241 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1012241 g1012241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50636) h  -- d = 50636: 7 | 405089+1, 643+1
    rw [show (2:ℕ) ^ 50636 = (2 ^ 200) ^ 253 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g405089 : 405089 ∈ P := S2 405089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 405089 (by norm_num))
    have g643 : 643 ∈ P := S1 643 (by norm_num) (by norm_num) (hnz (by norm_num)) 405089 g405089 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 405089 g405089 643 g643 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50684) h  -- d = 50684: 31 | 2851+1, 67579+1
    rw [show (2:ℕ) ^ 50684 = (2 ^ 200) ^ 253 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g405473 : 405473 ∈ P := S2 405473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 405473 (by norm_num))
    have g67579 : 67579 ∈ P := S1 67579 (by norm_num) (by norm_num) (hnz (by norm_num)) 405473 g405473 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 67579 g67579 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50756) h  -- d = 50756: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 50756 = (2 ^ 200) ^ 253 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39386657 : 39386657 ∈ P := S2 39386657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39386657 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 39386657 g39386657 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50812) h  -- d = 50812: 5^2 | 203249+1
    rw [show (2:ℕ) ^ 50812 = (2 ^ 200) ^ 254 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g203249 : 203249 ∈ P := S2 203249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 203249 g203249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50956) h  -- d = 50956: 11 | 1747063+1, 131+1
    rw [show (2:ℕ) ^ 50956 = (2 ^ 200) ^ 254 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24458881 : 24458881 ∈ P := S2 24458881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24458881 (by norm_num))
    have g1747063 : 1747063 ∈ P := S1 1747063 (by norm_num) (by norm_num) (hnz (by norm_num)) 24458881 g24458881 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1747063 g1747063 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 50972) h  -- d = 50972: 5^2 | 4281649+1
    rw [show (2:ℕ) ^ 50972 = (2 ^ 200) ^ 254 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4281649 : 4281649 ∈ P := S2 4281649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4281649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4281649 g4281649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51236) h  -- d = 51236: 11 | 14141137+1, 131+1
    rw [show (2:ℕ) ^ 51236 = (2 ^ 200) ^ 256 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14141137 : 14141137 ∈ P := S2 14141137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14141137 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 14141137 g14141137 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51316) h  -- d = 51316: 11 | 10057937+1, 152393+1
    rw [show (2:ℕ) ^ 51316 = (2 ^ 200) ^ 256 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10057937 : 10057937 ∈ P := S2 10057937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10057937 (by norm_num))
    have g152393 : 152393 ∈ P := S1 152393 (by norm_num) (by norm_num) (hnz (by norm_num)) 10057937 g10057937 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10057937 g10057937 152393 g152393 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51364) h  -- d = 51364: 5^2 | 11916449+1
    rw [show (2:ℕ) ^ 51364 = (2 ^ 200) ^ 256 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11916449 : 11916449 ∈ P := S2 11916449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11916449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11916449 g11916449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51412) h  -- d = 51412: 5^2 | 199+1
    rw [show (2:ℕ) ^ 51412 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5552497 : 5552497 ∈ P := S2 5552497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5552497 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 5552497 g5552497 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51596) h  -- d = 51596: 5 | 3508529+1, 389+1
    rw [show (2:ℕ) ^ 51596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3508529 : 3508529 ∈ P := S2 3508529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3508529 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3508529 g3508529 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51868) h  -- d = 51868: 5 | 6535369+1, 389+1
    rw [show (2:ℕ) ^ 51868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13070737 : 13070737 ∈ P := S2 13070737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13070737 (by norm_num))
    have g6535369 : 6535369 ∈ P := S1 6535369 (by norm_num) (by norm_num) (hnz (by norm_num)) 13070737 g13070737 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6535369 g6535369 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 51892) h  -- d = 51892: 17 | 2^51892+1, 207569+1
    rw [show (2:ℕ) ^ 51892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g207569 : 207569 ∈ P := S2 207569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207569 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 207569 g207569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52028) h  -- d = 52028: 5 | 79+1, 1129+1
    rw [show (2:ℕ) ^ 52028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1248673 : 1248673 ∈ P := S2 1248673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1248673 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1248673 g1248673 (by norm_num)
    have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 1248673 g1248673 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 1129 g1129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52036) h  -- d = 52036: 13 | 4995457+1, 389+1
    rw [show (2:ℕ) ^ 52036 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9990913 : 9990913 ∈ P := S2 9990913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9990913 (by norm_num))
    have g4995457 : 4995457 ∈ P := S1 4995457 (by norm_num) (by norm_num) (hnz (by norm_num)) 9990913 g9990913 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4995457 g4995457 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52132) h  -- d = 52132: 5 | 208529+1, 389+1
    rw [show (2:ℕ) ^ 52132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g208529 : 208529 ∈ P := S2 208529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 208529 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 208529 g208529 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52148) h  -- d = 52148: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 52148 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1042961 : 1042961 ∈ P := S2 1042961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1042961 (by norm_num))
    have g173827 : 173827 ∈ P := S1 173827 (by norm_num) (by norm_num) (hnz (by norm_num)) 1042961 g1042961 (by norm_num)
    have g43457 : 43457 ∈ P := S1 43457 (by norm_num) (by norm_num) (hnz (by norm_num)) 173827 g173827 (by norm_num)
    have g7243 : 7243 ∈ P := S1 7243 (by norm_num) (by norm_num) (hnz (by norm_num)) 43457 g43457 (by norm_num)
    have g1811 : 1811 ∈ P := S1 1811 (by norm_num) (by norm_num) (hnz (by norm_num)) 7243 g7243 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 1811 g1811 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52252) h  -- d = 52252: 11 | 6270241+1, 131+1
    rw [show (2:ℕ) ^ 52252 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6270241 : 6270241 ∈ P := S2 6270241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6270241 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6270241 g6270241 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52484) h  -- d = 52484: 7 | 419873+1, 13+1
    rw [show (2:ℕ) ^ 52484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g419873 : 419873 ∈ P := S2 419873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 419873 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 419873 g419873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 419873 g419873 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52508) h  -- d = 52508: 5^2 | 2940449+1
    rw [show (2:ℕ) ^ 52508 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2940449 : 2940449 ∈ P := S2 2940449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2940449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2940449 g2940449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52588) h  -- d = 52588: 13 | 389+1, 103+1
    rw [show (2:ℕ) ^ 52588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g3786337 : 3786337 ∈ P := S2 3786337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3786337 (by norm_num))
    have g4943 : 4943 ∈ P := S1 4943 (by norm_num) (by norm_num) (hnz (by norm_num)) 3786337 g3786337 (by norm_num)
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 4943 g4943 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52604) h  -- d = 52604: 5^2 | 631249+1
    rw [show (2:ℕ) ^ 52604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g631249 : 631249 ∈ P := S2 631249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 631249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 631249 g631249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52732) h  -- d = 52732: 5^2 | 3374849+1
    rw [show (2:ℕ) ^ 52732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3374849 : 3374849 ∈ P := S2 3374849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3374849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3374849 g3374849 (by norm_num)

theorem gaa25932_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({52748, 52868, 53068, 53236, 53308, 53348, 53356, 53804, 53852, 54716, 54748, 54772, 54844, 55028, 55364, 55652, 55684, 55772, 55852, 56044, 56228, 56324, 56572, 56692, 56828} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52748) h  -- d = 52748: 31 | 8650673+1, 2851+1
    rw [show (2:ℕ) ^ 52748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8650673 : 8650673 ∈ P := S2 8650673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8650673 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 8650673 g8650673 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 52868) h  -- d = 52868: 5 | 2960609+1, 29+1
    rw [show (2:ℕ) ^ 52868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2960609 : 2960609 ∈ P := S2 2960609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2960609 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 2960609 g2960609 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2960609 g2960609 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53068) h  -- d = 53068: 11 | 43+1, 131+1
    rw [show (2:ℕ) ^ 53068 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23562193 : 23562193 ∈ P := S2 23562193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23562193 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 23562193 g23562193 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53236) h  -- d = 53236: 5 | 12137809+1, 389+1
    rw [show (2:ℕ) ^ 53236 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24275617 : 24275617 ∈ P := S2 24275617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24275617 (by norm_num))
    have g12137809 : 12137809 ∈ P := S1 12137809 (by norm_num) (by norm_num) (hnz (by norm_num)) 24275617 g24275617 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12137809 g12137809 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53308) h  -- d = 53308: 5^2 | 319849+1
    rw [show (2:ℕ) ^ 53308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g639697 : 639697 ∈ P := S2 639697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639697 (by norm_num))
    have g319849 : 319849 ∈ P := S1 319849 (by norm_num) (by norm_num) (hnz (by norm_num)) 639697 g639697 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 319849 g319849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53348) h  -- d = 53348: 17 | 2^53348+1, 20805721+1
    rw [show (2:ℕ) ^ 53348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g41611441 : 41611441 ∈ P := S2 41611441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41611441 (by norm_num))
    have g20805721 : 20805721 ∈ P := S1 20805721 (by norm_num) (by norm_num) (hnz (by norm_num)) 41611441 g41611441 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 20805721 g20805721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53356) h  -- d = 53356: 5 | 2561089+1, 389+1
    rw [show (2:ℕ) ^ 53356 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2561089 : 2561089 ∈ P := S2 2561089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2561089 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2561089 g2561089 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53804) h  -- d = 53804: 13 | 233+1, 389+1
    rw [show (2:ℕ) ^ 53804 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19799873 : 19799873 ∈ P := S2 19799873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19799873 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 19799873 g19799873 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 53852) h  -- d = 53852: 5 | 7754689+1, 389+1
    rw [show (2:ℕ) ^ 53852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7754689 : 7754689 ∈ P := S2 7754689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7754689 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7754689 g7754689 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54716) h  -- d = 54716: 17^2 | 577+1
    rw [show (2:ℕ) ^ 54716 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22324129 : 22324129 ∈ P := S2 22324129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22324129 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 22324129 g22324129 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54748) h  -- d = 54748: 17 | 2^54748+1, 218993+1
    rw [show (2:ℕ) ^ 54748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g218993 : 218993 ∈ P := S2 218993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 218993 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 218993 g218993 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54772) h  -- d = 54772: 5 | 389+1, 1069+1
    rw [show (2:ℕ) ^ 54772 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g4819937 : 4819937 ∈ P := S2 4819937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4819937 (by norm_num))
    have g803323 : 803323 ∈ P := S1 803323 (by norm_num) (by norm_num) (hnz (by norm_num)) 4819937 g4819937 (by norm_num)
    have g4273 : 4273 ∈ P := S1 4273 (by norm_num) (by norm_num) (hnz (by norm_num)) 803323 g803323 (by norm_num)
    have g2137 : 2137 ∈ P := S1 2137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4273 g4273 (by norm_num)
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137 g2137 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 54844) h  -- d = 54844: 5 | 25886369+1, 862879+1
    rw [show (2:ℕ) ^ 54844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25886369 : 25886369 ∈ P := S2 25886369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25886369 (by norm_num))
    have g862879 : 862879 ∈ P := S1 862879 (by norm_num) (by norm_num) (hnz (by norm_num)) 25886369 g25886369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 25886369 g25886369 862879 g862879 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55028) h  -- d = 55028: 17 | 2^55028+1, 101+1
    rw [show (2:ℕ) ^ 55028 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g660337 : 660337 ∈ P := S2 660337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 660337 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 660337 g660337 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 101 g101 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55364) h  -- d = 55364: 5 | 664369+1, 27239089+1
    rw [show (2:ℕ) ^ 55364 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g664369 : 664369 ∈ P := S2 664369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 664369 (by norm_num))
    have g27239089 : 27239089 ∈ P := S2 27239089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27239089 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 664369 g664369 27239089 g27239089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55652) h  -- d = 55652: 31 | 2448689+1, 2851+1
    rw [show (2:ℕ) ^ 55652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2448689 : 2448689 ∈ P := S2 2448689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2448689 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2448689 g2448689 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55684) h  -- d = 55684: 7 | 13+1, 307+1
    rw [show (2:ℕ) ^ 55684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    have g1559153 : 1559153 ∈ P := S2 1559153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1559153 (by norm_num))
    have g4903 : 4903 ∈ P := S1 4903 (by norm_num) (by norm_num) (hnz (by norm_num)) 1559153 g1559153 (by norm_num)
    have g613 : 613 ∈ P := S1 613 (by norm_num) (by norm_num) (hnz (by norm_num)) 4903 g4903 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 613 g613 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55772) h  -- d = 55772: 5^2 | 17099+1
    rw [show (2:ℕ) ^ 55772 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33240113 : 33240113 ∈ P := S2 33240113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33240113 (by norm_num))
    have g1846673 : 1846673 ∈ P := S1 1846673 (by norm_num) (by norm_num) (hnz (by norm_num)) 33240113 g33240113 (by norm_num)
    have g102593 : 102593 ∈ P := S1 102593 (by norm_num) (by norm_num) (hnz (by norm_num)) 1846673 g1846673 (by norm_num)
    have g17099 : 17099 ∈ P := S1 17099 (by norm_num) (by norm_num) (hnz (by norm_num)) 102593 g102593 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17099 g17099 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 55852) h  -- d = 55852: 131 | 101917+1, 523+1
    rw [show (2:ℕ) ^ 55852 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g2680897 : 2680897 ∈ P := S2 2680897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2680897 (by norm_num))
    have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 2680897 g2680897 (by norm_num)
    exact absurd (S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 523 g523 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56044) h  -- d = 56044: 5 | 389+1, 29+1
    rw [show (2:ℕ) ^ 56044 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g224177 : 224177 ∈ P := S2 224177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224177 (by norm_num))
    have g37363 : 37363 ∈ P := S1 37363 (by norm_num) (by norm_num) (hnz (by norm_num)) 224177 g224177 (by norm_num)
    have g9341 : 9341 ∈ P := S1 9341 (by norm_num) (by norm_num) (hnz (by norm_num)) 37363 g37363 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 9341 g9341 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56228) h  -- d = 56228: 5^2 | 6522449+1
    rw [show (2:ℕ) ^ 56228 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6522449 : 6522449 ∈ P := S2 6522449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6522449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6522449 g6522449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56324) h  -- d = 56324: 5 | 675889+1, 67589+1
    rw [show (2:ℕ) ^ 56324 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 124 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g675889 : 675889 ∈ P := S2 675889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 675889 (by norm_num))
    have g67589 : 67589 ∈ P := S1 67589 (by norm_num) (by norm_num) (hnz (by norm_num)) 675889 g675889 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 675889 g675889 67589 g67589 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56572) h  -- d = 56572: 7 | 83+1, 13+1
    rw [show (2:ℕ) ^ 56572 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10182961 : 10182961 ∈ P := S2 10182961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10182961 (by norm_num))
    have g71711 : 71711 ∈ P := S1 71711 (by norm_num) (by norm_num) (hnz (by norm_num)) 10182961 g10182961 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 71711 g71711 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56692) h  -- d = 56692: 5 | 226769+1, 7559+1
    rw [show (2:ℕ) ^ 56692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g226769 : 226769 ∈ P := S2 226769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226769 (by norm_num))
    have g7559 : 7559 ∈ P := S1 7559 (by norm_num) (by norm_num) (hnz (by norm_num)) 226769 g226769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 226769 g226769 7559 g7559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56828) h  -- d = 56828: 5^2 | 40688849+1
    rw [show (2:ℕ) ^ 56828 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40688849 : 40688849 ∈ P := S2 40688849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40688849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40688849 g40688849 (by norm_num)

theorem gaa25932_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({56884, 57388, 57476, 57548, 57556, 57628, 57748, 57796, 58012, 58076, 58108, 58132, 58196, 58252, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 56884) h  -- d = 56884: 7^2 | 12641+1
    rw [show (2:ℕ) ^ 56884 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227537 : 227537 ∈ P := S2 227537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227537 (by norm_num))
    have g12641 : 12641 ∈ P := S1 12641 (by norm_num) (by norm_num) (hnz (by norm_num)) 227537 g227537 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12641 g12641 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57388) h  -- d = 57388: 11 | 109+1, 131+1
    rw [show (2:ℕ) ^ 57388 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g229553 : 229553 ∈ P := S2 229553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229553 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 229553 g229553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57476) h  -- d = 57476: 5 | 389+1, 269+1
    rw [show (2:ℕ) ^ 57476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g689713 : 689713 ∈ P := S2 689713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 689713 (by norm_num))
    have g344857 : 344857 ∈ P := S1 344857 (by norm_num) (by norm_num) (hnz (by norm_num)) 689713 g689713 (by norm_num)
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 344857 g344857 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 269 g269 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57548) h  -- d = 57548: 11^2 | 6675569+1
    rw [show (2:ℕ) ^ 57548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6675569 : 6675569 ∈ P := S2 6675569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6675569 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6675569 g6675569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57556) h  -- d = 57556: 11 | 2287+1, 131+1
    rw [show (2:ℕ) ^ 57556 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 156 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g690673 : 690673 ∈ P := S2 690673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 690673 (by norm_num))
    have g2287 : 2287 ∈ P := S1 2287 (by norm_num) (by norm_num) (hnz (by norm_num)) 690673 g690673 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2287 g2287 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57628) h  -- d = 57628: 31 | 3688193+1, 2851+1
    rw [show (2:ℕ) ^ 57628 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3688193 : 3688193 ∈ P := S2 3688193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3688193 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 3688193 g3688193 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57748) h  -- d = 57748: 17^2 | 577+1
    rw [show (2:ℕ) ^ 57748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1385953 : 1385953 ∈ P := S2 1385953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1385953 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1385953 g1385953 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 57796) h  -- d = 57796: 11 | 439+1, 131+1
    rw [show (2:ℕ) ^ 57796 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3005393 : 3005393 ∈ P := S2 3005393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3005393 (by norm_num))
    have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 3005393 g3005393 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58012) h  -- d = 58012: 5^2 | 232049+1
    rw [show (2:ℕ) ^ 58012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g232049 : 232049 ∈ P := S2 232049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 232049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 232049 g232049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58076) h  -- d = 58076: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 58076 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g1858433 : 1858433 ∈ P := S2 1858433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1858433 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1858433 g1858433 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58108) h  -- d = 58108: 5^2 | 349+1
    rw [show (2:ℕ) ^ 58108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g232433 : 232433 ∈ P := S2 232433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 232433 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 232433 g232433 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58132) h  -- d = 58132: 11 | 20927521+1, 135893+1
    rw [show (2:ℕ) ^ 58132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20927521 : 20927521 ∈ P := S2 20927521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20927521 (by norm_num))
    have g135893 : 135893 ∈ P := S1 135893 (by norm_num) (by norm_num) (hnz (by norm_num)) 20927521 g20927521 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 20927521 g20927521 135893 g135893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58196) h  -- d = 58196: 7 | 41+1, 251+1
    rw [show (2:ℕ) ^ 58196 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30029137 : 30029137 ∈ P := S2 30029137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30029137 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029137 g30029137 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029137 g30029137 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58252) h  -- d = 58252: 11 | 1631057+1, 131+1
    rw [show (2:ℕ) ^ 58252 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1631057 : 1631057 ∈ P := S2 1631057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1631057 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1631057 g1631057 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58372) h  -- d = 58372: 31 | 2851+1, 6109603+1
    rw [show (2:ℕ) ^ 58372 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 172 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g36657617 : 36657617 ∈ P := S2 36657617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36657617 (by norm_num))
    have g6109603 : 6109603 ∈ P := S1 6109603 (by norm_num) (by norm_num) (hnz (by norm_num)) 36657617 g36657617 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 6109603 g6109603 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58484) h  -- d = 58484: 17 | 2^58484+1, 20352433+1
    rw [show (2:ℕ) ^ 58484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20352433 : 20352433 ∈ P := S2 20352433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20352433 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 20352433 g20352433 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58532) h  -- d = 58532: 31 | 2851+1, 61+1
    rw [show (2:ℕ) ^ 58532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g5619073 : 5619073 ∈ P := S2 5619073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5619073 (by norm_num))
    have g2809537 : 2809537 ∈ P := S1 2809537 (by norm_num) (by norm_num) (hnz (by norm_num)) 5619073 g5619073 (by norm_num)
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 2809537 g2809537 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 61 g61 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58628) h  -- d = 58628: 5 | 19+1, 179+1
    rw [show (2:ℕ) ^ 58628 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 37 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15243281 : 15243281 ∈ P := S2 15243281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15243281 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 15243281 g15243281 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 15243281 g15243281 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58868) h  -- d = 58868: 5 | 89+1, 10709+1
    rw [show (2:ℕ) ^ 58868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40030241 : 40030241 ∈ P := S2 40030241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40030241 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 40030241 g40030241 (by norm_num)
    have g10709 : 10709 ∈ P := S1 10709 (by norm_num) (by norm_num) (hnz (by norm_num)) 40030241 g40030241 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 10709 g10709 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58892) h  -- d = 58892: 7^2 | 10600561+1
    rw [show (2:ℕ) ^ 58892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10600561 : 10600561 ∈ P := S2 10600561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10600561 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 10600561 g10600561 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 58948) h  -- d = 58948: 7 | 13+1, 3023+1
    rw [show (2:ℕ) ^ 58948 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 38 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g235793 : 235793 ∈ P := S2 235793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 235793 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 235793 g235793 (by norm_num)
    have g3023 : 3023 ∈ P := S1 3023 (by norm_num) (by norm_num) (hnz (by norm_num)) 235793 g235793 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3023 g3023 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59012) h  -- d = 59012: 17 | 2^59012+1, 1180241+1
    rw [show (2:ℕ) ^ 59012 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1180241 : 1180241 ∈ P := S2 1180241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1180241 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 1180241 g1180241 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59084) h  -- d = 59084: 5 | 79+1, 389+1
    rw [show (2:ℕ) ^ 59084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 39 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1181681 : 1181681 ∈ P := S2 1181681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1181681 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181681 g1181681 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59284) h  -- d = 59284: 7 | 711409+1, 10163+1
    rw [show (2:ℕ) ^ 59284 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g711409 : 711409 ∈ P := S2 711409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 711409 (by norm_num))
    have g10163 : 10163 ∈ P := S1 10163 (by norm_num) (by norm_num) (hnz (by norm_num)) 711409 g711409 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 711409 g711409 10163 g10163 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59308) h  -- d = 59308: 5 | 29+1, 79+1
    rw [show (2:ℕ) ^ 59308 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 40 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26332753 : 26332753 ∈ P := S2 26332753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26332753 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 26332753 g26332753 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 26332753 g26332753 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 79 g79 (by norm_num) (by norm_num)) (by norm_num)

theorem gaa25932_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({59468, 59788, 59828, 60052, 60484, 60596, 60692, 60748, 60868, 60932, 61084, 61396, 61532, 61604, 61612, 61652, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59468) h  -- d = 59468: 5^2 | 2140849+1
    rw [show (2:ℕ) ^ 59468 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 41 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2140849 : 2140849 ∈ P := S2 2140849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2140849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2140849 g2140849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59788) h  -- d = 59788: 5^2 | 11718449+1
    rw [show (2:ℕ) ^ 59788 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 42 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 42 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11718449 : 11718449 ∈ P := S2 11718449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11718449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11718449 g11718449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 59828) h  -- d = 59828: 11 | 25127761+1, 131+1
    rw [show (2:ℕ) ^ 59828 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 43 * 2 ^ 28 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 43 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25127761 : 25127761 ∈ P := S2 25127761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25127761 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 25127761 g25127761 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60052) h  -- d = 60052: 17 | 2^60052+1, 240209+1
    rw [show (2:ℕ) ^ 60052 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 44 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 44 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g240209 : 240209 ∈ P := S2 240209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 240209 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 240209 g240209 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60484) h  -- d = 60484: 5 | 239+1, 389+1
    rw [show (2:ℕ) ^ 60484 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1693553 : 1693553 ∈ P := S2 1693553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1693553 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1693553 g1693553 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 239 g239 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60596) h  -- d = 60596: 13 | 484769+1, 3635761+1
    rw [show (2:ℕ) ^ 60596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 46 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g484769 : 484769 ∈ P := S2 484769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 484769 (by norm_num))
    have g3635761 : 3635761 ∈ P := S2 3635761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3635761 (by norm_num))
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 484769 g484769 3635761 g3635761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60692) h  -- d = 60692: 5^2 | 2670449+1
    rw [show (2:ℕ) ^ 60692 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2670449 : 2670449 ∈ P := S2 2670449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2670449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2670449 g2670449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60748) h  -- d = 60748: 5 | 2186929+1, 9476689+1
    rw [show (2:ℕ) ^ 60748 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 47 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2186929 : 2186929 ∈ P := S2 2186929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2186929 (by norm_num))
    have g9476689 : 9476689 ∈ P := S2 9476689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9476689 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2186929 g2186929 9476689 g9476689 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60868) h  -- d = 60868: 5 | 4889+1, 389+1
    rw [show (2:ℕ) ^ 60868 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2434721 : 2434721 ∈ P := S2 2434721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2434721 (by norm_num))
    have g4889 : 4889 ∈ P := S1 4889 (by norm_num) (by norm_num) (hnz (by norm_num)) 2434721 g2434721 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4889 g4889 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 60932) h  -- d = 60932: 5 | 2681009+1, 29789+1
    rw [show (2:ℕ) ^ 60932 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 48 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2681009 : 2681009 ∈ P := S2 2681009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2681009 (by norm_num))
    have g29789 : 29789 ∈ P := S1 29789 (by norm_num) (by norm_num) (hnz (by norm_num)) 2681009 g2681009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2681009 g2681009 29789 g29789 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61084) h  -- d = 61084: 23 | 17592193+1, 2851+1
    rw [show (2:ℕ) ^ 61084 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 49 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17592193 : 17592193 ∈ P := S2 17592193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17592193 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 17592193 g17592193 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61396) h  -- d = 61396: 7 | 982337+1, 1231+1
    rw [show (2:ℕ) ^ 61396 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 50 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 50 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g982337 : 982337 ∈ P := S2 982337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 982337 (by norm_num))
    have g1231 : 1231 ∈ P := S1 1231 (by norm_num) (by norm_num) (hnz (by norm_num)) 982337 g982337 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 982337 g982337 1231 g1231 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61532) h  -- d = 61532: 13 | 492257+1, 233+1
    rw [show (2:ℕ) ^ 61532 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 51 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 51 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g492257 : 492257 ∈ P := S2 492257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 492257 (by norm_num))
    have g24366673 : 24366673 ∈ P := S2 24366673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24366673 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 24366673 g24366673 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 492257 g492257 233 g233 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61604) h  -- d = 61604: 23 | 1971329+1, 2851+1
    rw [show (2:ℕ) ^ 61604 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1971329 : 1971329 ∈ P := S2 1971329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1971329 (by norm_num))
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1971329 g1971329 2851 g2851 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61612) h  -- d = 61612: 5 | 1478689+1, 389+1
    rw [show (2:ℕ) ^ 61612 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 12 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2957377 : 2957377 ∈ P := S2 2957377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2957377 (by norm_num))
    have g1478689 : 1478689 ∈ P := S1 1478689 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957377 g2957377 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478689 g1478689 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61652) h  -- d = 61652: 11 | 493217+1, 131+1
    rw [show (2:ℕ) ^ 61652 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 52 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 52 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g493217 : 493217 ∈ P := S2 493217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 493217 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 493217 g493217 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61804) h  -- d = 61804: 13^2 | 2027+1
    rw [show (2:ℕ) ^ 61804 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 4 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12855233 : 12855233 ∈ P := S2 12855233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12855233 (by norm_num))
    have g2027 : 2027 ∈ P := S1 2027 (by norm_num) (by norm_num) (hnz (by norm_num)) 12855233 g12855233 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 61844) h  -- d = 61844: 31 | 2851+1, 63611+1
    rw [show (2:ℕ) ^ 61844 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 53 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4452769 : 4452769 ∈ P := S2 4452769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4452769 (by norm_num))
    have g63611 : 63611 ∈ P := S1 63611 (by norm_num) (by norm_num) (hnz (by norm_num)) 4452769 g4452769 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 63611 g63611 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62044) h  -- d = 62044: 5 | 19+1, 389+1
    rw [show (2:ℕ) ^ 62044 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g248177 : 248177 ∈ P := S2 248177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 248177 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 248177 g248177 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62108) h  -- d = 62108: 11 | 8887+1, 131+1
    rw [show (2:ℕ) ^ 62108 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 108 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 54 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10931009 : 10931009 ∈ P := S2 10931009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10931009 (by norm_num))
    have g8887 : 8887 ∈ P := S1 8887 (by norm_num) (by norm_num) (hnz (by norm_num)) 10931009 g10931009 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8887 g8887 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62276) h  -- d = 62276: 5 | 498209+1, 26654129+1
    rw [show (2:ℕ) ^ 62276 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 55 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g498209 : 498209 ∈ P := S2 498209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 498209 (by norm_num))
    have g26654129 : 26654129 ∈ P := S2 26654129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26654129 (by norm_num))
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 498209 g498209 26654129 g26654129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62476) h  -- d = 62476: 23 | 2851+1, 367+1
    rw [show (2:ℕ) ^ 62476 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g3748561 : 3748561 ∈ P := S2 3748561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3748561 (by norm_num))
    have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 3748561 g3748561 (by norm_num)
    have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 367 g367 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62516) h  -- d = 62516: 5 | 10502689+1, 95479+1
    rw [show (2:ℕ) ^ 62516 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 116 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10502689 : 10502689 ∈ P := S2 10502689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10502689 (by norm_num))
    have g95479 : 95479 ∈ P := S1 95479 (by norm_num) (by norm_num) (hnz (by norm_num)) 10502689 g10502689 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10502689 g10502689 95479 g95479 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62588) h  -- d = 62588: 5^2 | 6008449+1
    rw [show (2:ℕ) ^ 62588 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6008449 : 6008449 ∈ P := S2 6008449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6008449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6008449 g6008449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62596) h  -- d = 62596: 5 | 40562209+1, 509+1
    rw [show (2:ℕ) ^ 62596 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 196 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 56 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40562209 : 40562209 ∈ P := S2 40562209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40562209 (by norm_num))
    have g509 : 509 ∈ P := S1 509 (by norm_num) (by norm_num) (hnz (by norm_num)) 40562209 g40562209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 40562209 g40562209 509 g509 (by norm_num) (by norm_num)) (by norm_num)

theorem gaa25932_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ ({62684, 62732, 63044, 63164, 63188, 63268, 63548, 63676, 63836, 63892, 64132, 64348} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62684) h  -- d = 62684: 17 | 2^62684+1, 67+1
    rw [show (2:ℕ) ^ 62684 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 84 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1504417 : 1504417 ∈ P := S2 1504417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1504417 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 1504417 g1504417 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 62732) h  -- d = 62732: 17 | 2^62732+1, 18066817+1
    rw [show (2:ℕ) ^ 62732 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 57 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18066817 : 18066817 ∈ P := S2 18066817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18066817 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 18066817 g18066817 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63044) h  -- d = 63044: 7 | 1260881+1, 3026113+1
    rw [show (2:ℕ) ^ 63044 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 44 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1260881 : 1260881 ∈ P := S2 1260881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1260881 (by norm_num))
    have g3026113 : 3026113 ∈ P := S2 3026113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3026113 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1260881 g1260881 3026113 g3026113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63164) h  -- d = 63164: 17 | 2^63164+1, 67+1
    rw [show (2:ℕ) ^ 63164 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 164 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g505313 : 505313 ∈ P := S2 505313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 505313 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 505313 g505313 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63188) h  -- d = 63188: 11 | 1583+1, 131+1
    rw [show (2:ℕ) ^ 63188 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 59 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1516513 : 1516513 ∈ P := S2 1516513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1516513 (by norm_num))
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 1516513 g1516513 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1583 g1583 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63268) h  -- d = 63268: 5 | 1940219+1, 389+1
    rw [show (2:ℕ) ^ 63268 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 60 * 2 ^ 68 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 60 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g11641313 : 11641313 ∈ P := S2 11641313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11641313 (by norm_num))
    have g1940219 : 1940219 ∈ P := S1 1940219 (by norm_num) (by norm_num) (hnz (by norm_num)) 11641313 g11641313 (by norm_num)
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1940219 g1940219 389 g389 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63548) h  -- d = 63548: 13 | 21860513+1, 103+1
    rw [show (2:ℕ) ^ 63548 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 61 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g21860513 : 21860513 ∈ P := S2 21860513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21860513 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 21860513 g21860513 (by norm_num)
    exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 21860513 g21860513 103 g103 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63676) h  -- d = 63676: 5 | 389+1, 19+1
    rw [show (2:ℕ) ^ 63676 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 76 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 62 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    have g23687473 : 23687473 ∈ P := S2 23687473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23687473 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 23687473 g23687473 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63836) h  -- d = 63836: 17 | 2^63836+1, 2042753+1
    rw [show (2:ℕ) ^ 63836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 36 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2042753 : 2042753 ∈ P := S2 2042753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2042753 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2042753 g2042753 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 63892) h  -- d = 63892: 17 | 2^63892+1, 32201569+1
    rw [show (2:ℕ) ^ 63892 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 92 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 63 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32201569 : 32201569 ∈ P := S2 32201569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32201569 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 32201569 g32201569 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64132) h  -- d = 64132: 17 | 2^64132+1, 2351507+1
    rw [show (2:ℕ) ^ 64132 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 132 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 64 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14109041 : 14109041 ∈ P := S2 14109041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14109041 (by norm_num))
    have g2351507 : 2351507 ∈ P := S1 2351507 (by norm_num) (by norm_num) (hnz (by norm_num)) 14109041 g14109041 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2351507 g2351507 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 64348) h  -- d = 64348: 5 | 2316529+1, 389+1
    rw [show (2:ℕ) ^ 64348 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 148 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 65 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2316529 : 2316529 ∈ P := S2 2316529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2316529 (by norm_num))
    have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2316529 g2316529 389 g389 (by norm_num) (by norm_num)) (by norm_num)

theorem gaa25932_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∀ d ∈ (({47764, 47836, 47884, 48028, 48044, 48172, 48452, 48476, 48596, 48628, 48812, 48908, 49052, 49204, 49492, 49652, 49748, 49828, 49892, 50044, 50068, 50108, 50188, 50212, 50444} : Finset ℕ) ∪
      ({50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412, 51596, 51868, 51892, 52028, 52036, 52132, 52148, 52252, 52484, 52508, 52588, 52604, 52732} : Finset ℕ) ∪
      ({52748, 52868, 53068, 53236, 53308, 53348, 53356, 53804, 53852, 54716, 54748, 54772, 54844, 55028, 55364, 55652, 55684, 55772, 55852, 56044, 56228, 56324, 56572, 56692, 56828} : Finset ℕ) ∪
      ({56884, 57388, 57476, 57548, 57556, 57628, 57748, 57796, 58012, 58076, 58108, 58132, 58196, 58252, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308} : Finset ℕ) ∪
      ({59468, 59788, 59828, 60052, 60484, 60596, 60692, 60748, 60868, 60932, 61084, 61396, 61532, 61604, 61612, 61652, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596} : Finset ℕ) ∪
      ({62684, 62732, 63044, 63164, 63188, 63268, 63548, 63676, 63836, 63892, 64132, 64348} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((h | h) | h) | h) | h) | h
  · exact gaa25932_c0 hP h3P E d h
  · exact gaa25932_c1 hP h3P E d h
  · exact gaa25932_c2 hP h3P E d h
  · exact gaa25932_c3 hP h3P E d h
  · exact gaa25932_c4 hP h3P E d h
  · exact gaa25932_c5 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 hf b5 _ b7 b8 b9 b10 b11 b12 b13 b14 b15 => ?_⟩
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
  have t1 := gaa25932_sieve hP h3P E
  rw [ha] at t1
  have hsub : ∀ k ∈ ({11941, 11959, 11971, 12007, 12011, 12043, 12113, 12119, 12149, 12157, 12203, 12227, 12263, 12301, 12373, 12413, 12437, 12457, 12473, 12511, 12517, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973} ∪
      {13007, 13009, 13033, 13037, 13063, 13121, 13127, 13147, 13151, 13183, 13187, 13217, 13267, 13309, 13327, 13337, 13339, 13451, 13463, 13679, 13687, 13693, 13711, 13757, 13841, 13913, 13921, 13943, 13963, 14011, 14057, 14081, 14143, 14173, 14207, 14221, 14347, 14369, 14387, 14389} ∪
      {14407, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14563, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827, 14867, 14947, 14957, 15013, 15121, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15413, 15451, 15461, 15511, 15527} ∪
      {15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15797, 15817, 15887, 15919, 15959, 15973, 16033, 16087} : Finset ℕ),
      4 * k ∈ (({47764, 47836, 47884, 48028, 48044, 48172, 48452, 48476, 48596, 48628, 48812, 48908, 49052, 49204, 49492, 49652, 49748, 49828, 49892, 50044, 50068, 50108, 50188, 50212, 50444} : Finset ℕ) ∪
      ({50452, 50612, 50636, 50684, 50756, 50812, 50956, 50972, 51236, 51316, 51364, 51412, 51596, 51868, 51892, 52028, 52036, 52132, 52148, 52252, 52484, 52508, 52588, 52604, 52732} : Finset ℕ) ∪
      ({52748, 52868, 53068, 53236, 53308, 53348, 53356, 53804, 53852, 54716, 54748, 54772, 54844, 55028, 55364, 55652, 55684, 55772, 55852, 56044, 56228, 56324, 56572, 56692, 56828} : Finset ℕ) ∪
      ({56884, 57388, 57476, 57548, 57556, 57628, 57748, 57796, 58012, 58076, 58108, 58132, 58196, 58252, 58372, 58484, 58532, 58628, 58868, 58892, 58948, 59012, 59084, 59284, 59308} : Finset ℕ) ∪
      ({59468, 59788, 59828, 60052, 60484, 60596, 60692, 60748, 60868, 60932, 61084, 61396, 61532, 61604, 61612, 61652, 61804, 61844, 62044, 62108, 62276, 62476, 62516, 62588, 62596} : Finset ℕ) ∪
      ({62684, 62732, 63044, 63164, 63188, 63268, 63548, 63676, 63836, 63892, 64132, 64348} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({11941, 11959, 11971, 12007, 12011, 12043, 12113, 12119, 12149, 12157, 12203, 12227, 12263, 12301, 12373, 12413, 12437, 12457, 12473, 12511, 12517, 12527, 12547, 12553, 12611, 12613, 12653, 12659, 12671, 12689, 12703, 12739, 12743, 12809, 12829, 12841, 12853, 12899, 12967, 12973} ∪
      {13007, 13009, 13033, 13037, 13063, 13121, 13127, 13147, 13151, 13183, 13187, 13217, 13267, 13309, 13327, 13337, 13339, 13451, 13463, 13679, 13687, 13693, 13711, 13757, 13841, 13913, 13921, 13943, 13963, 14011, 14057, 14081, 14143, 14173, 14207, 14221, 14347, 14369, 14387, 14389} ∪
      {14407, 14437, 14449, 14503, 14519, 14527, 14533, 14549, 14563, 14593, 14621, 14633, 14657, 14717, 14723, 14737, 14753, 14771, 14821, 14827, 14867, 14947, 14957, 15013, 15121, 15149, 15173, 15187, 15217, 15233, 15271, 15349, 15383, 15401, 15403, 15413, 15451, 15461, 15511, 15527} ∪
      {15569, 15619, 15629, 15647, 15649, 15671, 15683, 15761, 15791, 15797, 15817, 15887, 15919, 15959, 15973, 16033, 16087} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := t1 _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 1192 = 596
  · exact (h1 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14 b15).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 hf hc hK b5 b7 b8 b9 b10 b11 b12 b13 b14 b15).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1
