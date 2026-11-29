import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H3
-- Author: Robert Leshner (rleshner), with AI assistance.
-- All four residue classes k in {227, 233, 239, 263} are empty, so A = 0 works:
--   k = 227 (8k = 1816): 50849 | 2^1816 + 1, and 5^2 | 50849 + 1.
--   k = 233 (8k = 1864): 7457 and 11407681 both divide 2^1864 + 1, and 11 divides both 7457 + 1 and 11407681 + 1.
--   k = 239 (8k = 1912): 7649 | 2^1912 + 1, and 5^2 | 7649 + 1.
--   k = 263 (8k = 2104): 58913 | 2^2104 + 1 -> 1091 -> 13, and 7 divides both 1091 + 1 and 13 + 1.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem dvd_two_pow_add_one {q d : ℕ} (h : (2 : ZMod q) ^ d + 1 = 0) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem prime_50849 : Nat.Prime 50849 := by
  refine lucas_primality 50849 (3 : ZMod 50849) ?_ (fun q hq hd => ?_)
  · rw [show 50849 - 1 = 50848 from by norm_num]
    reduce_mod_char
  · have e : 50849 - 1 = [2 ^ 5, 7 ^ 1, 227 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50849 - 1) / 2 = 25424 from by norm_num]
      have h2 : (3 : ZMod 50849) ^ 25424 = ((50848 : ℕ) : ZMod 50849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50849 - 1) / 7 = 7264 from by norm_num]
      have h2 : (3 : ZMod 50849) ^ 7264 = ((20081 : ℕ) : ZMod 50849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50849 - 1) / 227 = 224 from by norm_num]
      have h2 : (3 : ZMod 50849) ^ 224 = ((29864 : ℕ) : ZMod 50849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_11407681 : Nat.Prime 11407681 := by
  refine lucas_primality 11407681 (7 : ZMod 11407681) ?_ (fun q hq hd => ?_)
  · rw [show 11407681 - 1 = 11407680 from by norm_num]
    reduce_mod_char
  · have e : 11407681 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 1, 17 ^ 1, 233 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11407681 - 1) / 2 = 5703840 from by norm_num]
      have h2 : (7 : ZMod 11407681) ^ 5703840 = ((11407680 : ℕ) : ZMod 11407681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11407681 - 1) / 3 = 3802560 from by norm_num]
      have h2 : (7 : ZMod 11407681) ^ 3802560 = ((9911063 : ℕ) : ZMod 11407681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11407681 - 1) / 5 = 2281536 from by norm_num]
      have h2 : (7 : ZMod 11407681) ^ 2281536 = ((2278276 : ℕ) : ZMod 11407681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11407681 - 1) / 17 = 671040 from by norm_num]
      have h2 : (7 : ZMod 11407681) ^ 671040 = ((9296736 : ℕ) : ZMod 11407681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11407681 - 1) / 233 = 48960 from by norm_num]
      have h2 : (7 : ZMod 11407681) ^ 48960 = ((1737822 : ℕ) : ZMod 11407681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_58913 : Nat.Prime 58913 := by
  refine lucas_primality 58913 (3 : ZMod 58913) ?_ (fun q hq hd => ?_)
  · rw [show 58913 - 1 = 58912 from by norm_num]
    reduce_mod_char
  · have e : 58913 - 1 = [2 ^ 5, 7 ^ 1, 263 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (58913 - 1) / 2 = 29456 from by norm_num]
      have h2 : (3 : ZMod 58913) ^ 29456 = ((58912 : ℕ) : ZMod 58913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (58913 - 1) / 7 = 8416 from by norm_num]
      have h2 : (3 : ZMod 58913) ^ 8416 = ((44604 : ℕ) : ZMod 58913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (58913 - 1) / 263 = 224 from by norm_num]
      have h2 : (3 : ZMod 58913) ^ 224 = ((19186 : ℕ) : ZMod 58913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem k_d1816 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1816 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hdq : 50849 ∣ 2 ^ 1816 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g50849 : 50849 ∈ P :=
    S2 50849 prime_50849 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 50849 g50849 (by norm_num)

private theorem k_d1864 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1864 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hd1 : 7457 ∣ 2 ^ 1864 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have hd2 : 11407681 ∣ 2 ^ 1864 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g7457 : 7457 ∈ P :=
    S2 7457 (by norm_num) (by norm_num) (hnz (by norm_num)) (hd1.trans hd)
  have g11407681 : 11407681 ∈ P :=
    S2 11407681 prime_11407681 (by norm_num) (hnz (by norm_num)) (hd2.trans hd)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 7457 g7457 11407681 g11407681
    (by norm_num) (by norm_num)) (by norm_num)

private theorem k_d1912 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1912 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hdq : 7649 ∣ 2 ^ 1912 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g7649 : 7649 ∈ P :=
    S2 7649 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7649 g7649 (by norm_num)

private theorem k_d2104 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2104 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hdq : 58913 ∣ 2 ^ 2104 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g58913 : 58913 ∈ P :=
    S2 58913 prime_58913 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  have g1091 : 1091 ∈ P :=
    S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 58913 g58913 (by norm_num)
  have g13 : 13 ∈ P :=
    S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1091 g1091 13 g13
    (by norm_num) (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  refine ⟨0, fun n h hiff ⟨k, hk, hcls⟩ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have hD : n.factorization 2 % (2 * 1816) = 1816 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1816 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1816) hD)
  · have hD : n.factorization 2 % (2 * 1864) = 1864 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1864 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1864) hD)
  · have hD : n.factorization 2 % (2 * 1912) = 1912 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1912 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1912) hD)
  · have hD : n.factorization 2 % (2 * 2104) = 2104 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d2104 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2104) hD)
