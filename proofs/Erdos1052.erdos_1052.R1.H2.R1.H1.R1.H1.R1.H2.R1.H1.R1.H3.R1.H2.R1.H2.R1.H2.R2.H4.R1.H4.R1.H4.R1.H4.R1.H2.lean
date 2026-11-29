import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2
-- Author: Robert Leshner (rleshner), with AI assistance.
-- All four residue classes k in {173, 179, 211, 223} are empty, so A = 0 works:
--   k = 173 (8k = 1384): 166081 | 2^1384 + 1 -> 11863 -> 1483, and 7 divides both 166081 + 1 and 1483 + 1.
--   k = 179 (8k = 1432): 6925153 | 2^1432 + 1 -> 577, and 17^2 | 577 + 1.
--   k = 211 (8k = 1688): 94529 | 2^1688 + 1 -> 137, and 23 divides both 94529 + 1 and 137 + 1.
--   k = 223 (8k = 1784): 784961 | 2^1784 + 1 -> 43609, and 7^2 | 43609 + 1.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem dvd_two_pow_add_one {q d : ℕ} (h : (2 : ZMod q) ^ d + 1 = 0) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem prime_166081 : Nat.Prime 166081 := by
  refine lucas_primality 166081 (19 : ZMod 166081) ?_ (fun q hq hd => ?_)
  · rw [show 166081 - 1 = 166080 from by norm_num]
    reduce_mod_char
  · have e : 166081 - 1 = [2 ^ 6, 3 ^ 1, 5 ^ 1, 173 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166081 - 1) / 2 = 83040 from by norm_num]
      have h2 : (19 : ZMod 166081) ^ 83040 = ((166080 : ℕ) : ZMod 166081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166081 - 1) / 3 = 55360 from by norm_num]
      have h2 : (19 : ZMod 166081) ^ 55360 = ((76103 : ℕ) : ZMod 166081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166081 - 1) / 5 = 33216 from by norm_num]
      have h2 : (19 : ZMod 166081) ^ 33216 = ((33550 : ℕ) : ZMod 166081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (166081 - 1) / 173 = 960 from by norm_num]
      have h2 : (19 : ZMod 166081) ^ 960 = ((56522 : ℕ) : ZMod 166081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_6925153 : Nat.Prime 6925153 := by
  refine lucas_primality 6925153 (5 : ZMod 6925153) ?_ (fun q hq hd => ?_)
  · rw [show 6925153 - 1 = 6925152 from by norm_num]
    reduce_mod_char
  · have e : 6925153 - 1 = [2 ^ 5, 3 ^ 1, 13 ^ 1, 31 ^ 1, 179 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6925153 - 1) / 2 = 3462576 from by norm_num]
      have h2 : (5 : ZMod 6925153) ^ 3462576 = ((6925152 : ℕ) : ZMod 6925153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6925153 - 1) / 3 = 2308384 from by norm_num]
      have h2 : (5 : ZMod 6925153) ^ 2308384 = ((6262180 : ℕ) : ZMod 6925153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6925153 - 1) / 13 = 532704 from by norm_num]
      have h2 : (5 : ZMod 6925153) ^ 532704 = ((3588234 : ℕ) : ZMod 6925153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6925153 - 1) / 31 = 223392 from by norm_num]
      have h2 : (5 : ZMod 6925153) ^ 223392 = ((3255791 : ℕ) : ZMod 6925153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6925153 - 1) / 179 = 38688 from by norm_num]
      have h2 : (5 : ZMod 6925153) ^ 38688 = ((3888854 : ℕ) : ZMod 6925153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_94529 : Nat.Prime 94529 := by
  refine lucas_primality 94529 (3 : ZMod 94529) ?_ (fun q hq hd => ?_)
  · rw [show 94529 - 1 = 94528 from by norm_num]
    reduce_mod_char
  · have e : 94529 - 1 = [2 ^ 6, 7 ^ 1, 211 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (94529 - 1) / 2 = 47264 from by norm_num]
      have h2 : (3 : ZMod 94529) ^ 47264 = ((94528 : ℕ) : ZMod 94529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (94529 - 1) / 7 = 13504 from by norm_num]
      have h2 : (3 : ZMod 94529) ^ 13504 = ((3154 : ℕ) : ZMod 94529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (94529 - 1) / 211 = 448 from by norm_num]
      have h2 : (3 : ZMod 94529) ^ 448 = ((46951 : ℕ) : ZMod 94529) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_784961 : Nat.Prime 784961 := by
  refine lucas_primality 784961 (3 : ZMod 784961) ?_ (fun q hq hd => ?_)
  · rw [show 784961 - 1 = 784960 from by norm_num]
    reduce_mod_char
  · have e : 784961 - 1 = [2 ^ 6, 5 ^ 1, 11 ^ 1, 223 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (784961 - 1) / 2 = 392480 from by norm_num]
      have h2 : (3 : ZMod 784961) ^ 392480 = ((784960 : ℕ) : ZMod 784961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (784961 - 1) / 5 = 156992 from by norm_num]
      have h2 : (3 : ZMod 784961) ^ 156992 = ((734512 : ℕ) : ZMod 784961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (784961 - 1) / 11 = 71360 from by norm_num]
      have h2 : (3 : ZMod 784961) ^ 71360 = ((659986 : ℕ) : ZMod 784961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (784961 - 1) / 223 = 3520 from by norm_num]
      have h2 : (3 : ZMod 784961) ^ 3520 = ((65633 : ℕ) : ZMod 784961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_43609 : Nat.Prime 43609 := by
  refine lucas_primality 43609 (14 : ZMod 43609) ?_ (fun q hq hd => ?_)
  · rw [show 43609 - 1 = 43608 from by norm_num]
    reduce_mod_char
  · have e : 43609 - 1 = [2 ^ 3, 3 ^ 1, 23 ^ 1, 79 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43609 - 1) / 2 = 21804 from by norm_num]
      have h2 : (14 : ZMod 43609) ^ 21804 = ((43608 : ℕ) : ZMod 43609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43609 - 1) / 3 = 14536 from by norm_num]
      have h2 : (14 : ZMod 43609) ^ 14536 = ((14720 : ℕ) : ZMod 43609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43609 - 1) / 23 = 1896 from by norm_num]
      have h2 : (14 : ZMod 43609) ^ 1896 = ((34509 : ℕ) : ZMod 43609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43609 - 1) / 79 = 552 from by norm_num]
      have h2 : (14 : ZMod 43609) ^ 552 = ((21429 : ℕ) : ZMod 43609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem k_d1384 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1384 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hdq : 166081 ∣ 2 ^ 1384 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g166081 : 166081 ∈ P :=
    S2 166081 prime_166081 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  have g11863 : 11863 ∈ P :=
    S1 11863 (by norm_num) (by norm_num) (hnz (by norm_num)) 166081 g166081 (by norm_num)
  have g1483 : 1483 ∈ P :=
    S1 1483 (by norm_num) (by norm_num) (hnz (by norm_num)) 11863 g11863 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 166081 g166081 1483 g1483
    (by norm_num) (by norm_num)) (by norm_num)

private theorem k_d1432 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1432 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hdq : 6925153 ∣ 2 ^ 1432 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g6925153 : 6925153 ∈ P :=
    S2 6925153 prime_6925153 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  have g577 : 577 ∈ P :=
    S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 6925153 g6925153 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)

private theorem k_d1688 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1688 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hdq : 94529 ∣ 2 ^ 1688 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g94529 : 94529 ∈ P :=
    S2 94529 prime_94529 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  have g137 : 137 ∈ P :=
    S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 94529 g94529 (by norm_num)
  exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 94529 g94529 137 g137
    (by norm_num) (by norm_num)) (by norm_num)

private theorem k_d1784 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1784 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hdq : 784961 ∣ 2 ^ 1784 + 1 := dvd_two_pow_add_one (by reduce_mod_char)
  have g784961 : 784961 ∈ P :=
    S2 784961 prime_784961 (by norm_num) (hnz (by norm_num)) (hdq.trans hd)
  have g43609 : 43609 ∈ P :=
    S1 43609 prime_43609 (by norm_num) (hnz (by norm_num)) 784961 g784961 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 43609 g43609 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  · have hD : n.factorization 2 % (2 * 1384) = 1384 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1384 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1384) hD)
  · have hD : n.factorization 2 % (2 * 1432) = 1432 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1432 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1432) hD)
  · have hD : n.factorization 2 % (2 * 1688) = 1688 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1688 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1688) hD)
  · have hD : n.factorization 2 % (2 * 1784) = 1784 := by rw [ha]; exact hcls
    exact OMA.Helpers.k_d1784 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1784) hD)
