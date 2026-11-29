import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R1
-- The class is empty, so A = 0 works. From a mod 1112 = 556 and a mod 1048 = 524, a is an odd multiple of
-- 72836 = 4 * 131 * 139, so 2^72836 + 1 divides 2^a + 1.
-- Forced simple primes of n: 582689 and 2330753 (prime factors of 2^72836 + 1); 388459 <- 2330753 (388459 divides 2330753 + 1).
-- Contradiction: 5 divides both 582689 + 1 and 388459 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem cls_72836 {a : ℕ} (h1 : a % 1112 = 556) (h2 : a % 1048 = 524) : a % (2 * 72836) = 72836 := by
  omega

/-- `a` is not an odd multiple of `72836` when a power of `3` is the only repeated odd prime power. -/
theorem k_d72836 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 72836 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 72836 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 36 by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 108 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 :=
    fun x hx => hx.trans hd
  have g582689 : 582689 ∈ P :=
    S2 582689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 582689 (by norm_num))
  have g2330753 : 2330753 ∈ P :=
    S2 2330753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2330753 (by norm_num))
  have g388459 : 388459 ∈ P :=
    S1 388459 (by norm_num) (by norm_num) (hnz (by norm_num)) 2330753 g2330753 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 582689 g582689 388459 g388459 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff x2 x3 x4 x5 x6 x7 hA hB x10 x11 x12 x13 x14 x15 x16 x17 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 72836) = 72836 := by
    rw [ha]
    exact OMA.Helpers.cls_72836 hA hB
  exact OMA.Helpers.k_d72836 hP E (two_pow_add_one_dvd_of_odd_mul (d := 72836) hD)
