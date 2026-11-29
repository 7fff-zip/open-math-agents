import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n (here with exponent 13), and
-- a = padicValNat 2 n is an odd multiple of 472 (a mod 944 = 472).  This case is impossible, so any bound works.
-- The argument uses neither the exponent of 3 nor the other conditions on a.

namespace S17E1052L472

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- Section 1. Lucas certificates for the 23-digit prime factor P23 = 25342605037666235678081 of 2^472 + 1.
-- 2^472 + 1 = 257 * P23 * P118 (factorization from factordb.com; only the divisibility by P23 is used and it is
-- checked below by norm_num).  P23 - 1 = 2^7 * 5 * 59 * 41771 * 69439 * 231388057 and
-- 231388057 - 1 = 2^3 * 3^3 * 1071241 (computed for this file).  The certificate pattern is the one of the
-- theorems prime_<p> in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- (lucas_primality and reduce_mod_char).

theorem cast_ne_one_472 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

theorem pr472_231388057 : Nat.Prime 231388057 := by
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
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 3 = 77129352 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 77129352 = ((112171281 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 1071241 = 216 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 216 = ((57968207 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)

theorem pr472_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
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
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 5 = 5068521007533247135616 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 5068521007533247135616 = ((12045453840338671229439 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 59 = 429535678604512469120 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 429535678604512469120 = ((25342605036566724050305 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 41771 = 606703335751268480 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 606703335751268480 = ((6111894263212213026581 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 69439 = 364962125573038720 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 364962125573038720 = ((14472089964485463320930 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr472_231388057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 231388057 = 109524257069440 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 109524257069440 = ((20984638124727778467482 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_472 (by norm_num) (by norm_num)

-- Section 2. The class a = 472 mod 944 is impossible, whatever the exponent e of 3.
-- If a is an odd multiple of 472 then 2^472 + 1 divides 2^a + 1, so its prime factor P23 is a simple prime
-- of n (facts, part S2).  P23 + 1 = 2 * 3 * 29 * 73 * 673 * 2964586199370767, so 673 is a simple prime of n (S1);
-- 673 + 1 = 2 * 337, so 337 is a simple prime of n (S1); and 337 + 1 = 2 * 13^2.  The square 13^2 divides p + 1
-- for the simple prime p = 337, but 13 can divide n only once: contradiction (S6).
theorem not_odd_mul_472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    m % (2 * 472) ≠ 472 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 472) h
  have epow : (2 : ℕ) ^ 472 = 2 ^ 236 * 2 ^ 236 := by rw [← pow_add]
  rw [epow] at hd
  have qbig : 25342605037666235678081 ∣ 2 ^ 236 * 2 ^ 236 + 1 := ⟨481179036509768497015420550457208111785134994520324398393188410902867439380014463968159960257772718696016930349075972737, by norm_num⟩
  have gbig : 25342605037666235678081 ∈ P := S2 25342605037666235678081 pr472_25342605037666235678081 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 25342605037666235678081 gbig (by norm_num)
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_472 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hc : padicValNat 2 n % 944 = 472) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h9 : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num)).trans h9
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have t1 := not_odd_mul_472 hP E
  rw [ha] at t1
  exact t1 hc

end S17E1052L472


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h hiff _ _ _ _ _ _ _ hc _ _
  exact (S17E1052L472.no_upn_472 h hiff hc).elim
