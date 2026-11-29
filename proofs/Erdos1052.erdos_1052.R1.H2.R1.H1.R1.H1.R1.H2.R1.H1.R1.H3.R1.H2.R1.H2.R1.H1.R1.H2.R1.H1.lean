import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @defvs
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     n.factorization 3 = 11 →     padicValNat 2 n % 16 = 8 →     262 ≤ padicValNat 2 n →     (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →       padicValNat 2 n % (2 * d) ≠ d) →     padicValNat 2 n % 1136 = 568 →     (∀ k ∈ ({18353, 18427, 18467, 18503, 18517, 18553, 18583, 18587, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603, 19637, 19699, 19709, 19727} ∪       {19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20747, 20759, 20773, 20803, 20807, 20929, 21023} ∪       {21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21557, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21899, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247, 22259, 22327, 22343, 22361, 22409, 22441} ∪       {22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563, 23599, 23663, 23743, 23747, 23761, 23767} ∪       {23801, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183, 25189, 25219} : Finset ℕ),       padicValNat 2 n % (16 * k) ≠ 8 * k) →     padicValNat 2 n % 976 ≠ 488 →     padicValNat 2 n % 944 = 472 →     padicValNat 2 n % 48 = 40 →     padicValNat 2 n % 848 ≠ 424 →     padicValNat 2 n ≤ A  -- H2: a is bounded when a mod 1136 <> 568.

/-! Proof: the hypotheses are contradictory. From a mod 1136 = 568 and a mod 944 = 472,
a is an odd multiple of 33512, so 2^33512 + 1 divides 2^a + 1. Its prime factors 257 and
57506593 are simple primes of n. Then 57506594 = 2 * 29 * 991493 puts 991493 among them,
and 43 divides both 257 + 1 and 991493 + 1: a prime with two sources. Same frame as the
parent file's main theorem (kernel_balance_one, then facts). -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem crt_33512 {a : ℕ} (h1 : a % 1136 = 568) (h2 : a % 944 = 472) :
    a % (2 * 33512) = 33512 := by
  omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ hc _ _ h944 _ _ => ?_⟩
  exfalso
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
  rw [he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  have hm : n.factorization 2 % (2 * 33512) = 33512 := by rw [ha]; exact crt_33512 hc h944
  have hd := two_pow_add_one_dvd_of_odd_mul hm
  rw [show (2:ℕ) ^ 33512 = (2 ^ 200) ^ 167 * 2 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 167 * 2 ^ 112 + 1 → x ∣ 2 ^ n.factorization 2 + 1 :=
    fun x hx => hx.trans hd
  have g257 := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have gq :=
    S2 57506593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57506593 (by norm_num))
  have gr :=
    S1 991493 (by norm_num) (by norm_num) (hnz (by norm_num)) 57506593 gq (by norm_num)
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 991493 gr
    (by norm_num) (by norm_num)) (by norm_num)
