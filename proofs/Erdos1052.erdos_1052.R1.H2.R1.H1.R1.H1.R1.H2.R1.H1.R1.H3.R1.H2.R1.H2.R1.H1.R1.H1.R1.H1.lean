import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1: its hypotheses include a mod 944 = 472, which the ancestor proof shows is impossible
-- (with n unitary perfect, 3 the only repeated odd prime, exponent 11), so A = 0 works. Everything up to
-- OMA.solution is copied verbatim from the ancestor merged proof; only the intro pattern changes.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Ancestor proof credit: @ReSparkOS
-- The class a = 472 mod 944 is empty, so A = 0 works.
-- a is an odd multiple of 472, so 2^472 + 1 divides 2^a + 1. Its prime factor
-- q = 25342605037666235678081 (Lucas certificate below, q - 1 = 2^7 * 5 * 59 * 41771 * 69439 * 231388057)
-- is a simple prime of n, and q + 1 = 2 * 3 * 29 * 73 * 673 * 2964586199370767 makes 29 and 73 simple.
-- Then 37 (74 = 2 * 37) and 19 (38 = 2 * 19) are simple, and 5 divides both 29 + 1 and 19 + 1,
-- while an odd prime other than 3 occurs only once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_231388057 : Nat.Prime 231388057 := by
  refine lucas_primality 231388057 (5 : ZMod 231388057) ?_ (fun q hq hd => ?_)
  · rw [show 231388057 - 1 = 231388056 from by norm_num]
    reduce_mod_char
  · have e : 231388057 - 1 = [2 ^ 3, 3 ^ 3, 1071241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 2 = 115694028 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 115694028 = ((231388056 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 3 = 77129352 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 77129352 = ((112171281 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 1071241 = 216 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 216 = ((57968207 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine lucas_primality 25342605037666235678081 (3 : ZMod 25342605037666235678081) ?_ (fun q hq hd => ?_)
  · rw [show 25342605037666235678081 - 1 = 25342605037666235678080 from by norm_num]
    reduce_mod_char
  · have e : 25342605037666235678081 - 1 = [2 ^ 7, 5 ^ 1, 59 ^ 1, 41771 ^ 1, 69439 ^ 1, 231388057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 2 = 12671302518833117839040 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 12671302518833117839040 = ((25342605037666235678080 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 5 = 5068521007533247135616 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 5068521007533247135616 = ((12045453840338671229439 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 59 = 429535678604512469120 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 429535678604512469120 = ((25342605036566724050305 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 41771 = 606703335751268480 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 606703335751268480 = ((6111894263212213026581 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 69439 = 364962125573038720 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 364962125573038720 = ((14472089964485463320930 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_231388057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 231388057 = 109524257069440 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 109524257069440 = ((20984638124727778467482 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `472` when a power of `3` is the only repeated odd prime power:
the prime `q = 25342605037666235678081` of `2 ^ 472 + 1` forces `29` and `73 -> 37 -> 19`, and `5`
divides both `29 + 1` and `19 + 1`. -/
theorem k_d472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 472 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 472 = (2 ^ 200) ^ 2 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have gq : 25342605037666235678081 ∈ P :=
    S2 25342605037666235678081 prime_25342605037666235678081 (by norm_num) (hnz (by norm_num))
      (R 25342605037666235678081 (by norm_num))
  have g29 : 29 ∈ P :=
    S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25342605037666235678081 gq (by norm_num)
  have g73 : 73 ∈ P :=
    S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 25342605037666235678081 gq (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem ancestor_main :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ h472 _ _ => ?_⟩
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
  have h472' : n.factorization 2 % (2 * 472) = 472 := by
    rw [ha]
    exact h472
  exact OMA.Helpers.k_d472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 472) h472')

theorem OMA.Helpers.no_d472 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (h472 : padicValNat 2 n % 944 = 472) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hle : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    generalize hk : n.factorization r = k
    rw [hk] at hpos hle
    cases k with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ m =>
      cases m with
      | zero => rfl
      | succ j => exact absurd (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))) hle
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have h472' : n.factorization 2 % (2 * 472) = 472 := by
    rw [ha]
    exact h472
  exact OMA.Helpers.k_d472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 472) h472')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact ⟨0, fun _ h hiff he _ _ _ _ _ _ h472 _ _ => False.elim (OMA.Helpers.no_d472 h hiff he h472)⟩
