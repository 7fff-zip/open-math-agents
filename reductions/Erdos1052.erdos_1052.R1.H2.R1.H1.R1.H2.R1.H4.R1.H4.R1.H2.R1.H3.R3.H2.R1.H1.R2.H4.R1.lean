import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2
import Mathlib.Data.Nat.Bits
import Mathlib.NumberTheory.LucasPrimality

/-!
Six exact two-adic valuations of the exponent of 257 force impossible
prime suppliers. For the remaining valuations, split at 75 to isolate
the finite list of smaller levels from the unbounded tail.
-/

namespace OMA.Erdos1052Layers

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
  (base_facts)

private theorem fold_pow {p b : ℕ} (bits : List Bool) (e x : ℕ)
    (h : (b : ZMod p) ^ e = (x : ZMod p)) :
    (b : ZMod p) ^ (bits.foldl (fun e bit => if bit then 2 * e + 1 else 2 * e) e) =
      (bits.foldl (fun x bit => if bit then (x * x % p) * (b % p) % p else x * x % p) x : ℕ) := by
  induction bits generalizing e x with
  | nil => exact h
  | cons bit bits ih =>
    cases bit
    · apply ih
      simp only [Bool.false_eq_true, if_false]
      rw [show 2 * e = e + e by omega, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
    · apply ih
      simp only [if_true]
      rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem pow_cert {p b e x : ℕ}
    (he : e.bits.reverse.foldl (fun t bit => if bit then 2 * t + 1 else 2 * t) 0 = e)
    (hx : e.bits.reverse.foldl (fun t bit => if bit then (t * t % p) * (b % p) % p else t * t % p) 1 = x) :
    (b : ZMod p) ^ e = (x : ZMod p) := by
  have h := fold_pow (p := p) (b := b) e.bits.reverse 0 1 (by simp)
  rwa [he, hx] at h

private theorem ne_one_of_residue {p x : ℕ} (h : x % p ≠ 1 % p) :
    (x : ZMod p) ≠ 1 := fun he =>
  h ((ZMod.natCast_eq_natCast_iff' x 1 p).mp (by simpa using he))

private theorem iter_mod (b d k : ℕ) :
    (fun x : ℕ => x ^ 2 % d)^[k] (b % d) = b ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private theorem modular_witness {b d k : ℕ}
    (cert : (fun x : ℕ => x ^ 2 % d)^[k] (b % d) + 1 = d) : d ∣ b ^ (2 ^ k) + 1 := by
  rw [iter_mod] at cert
  have divmod := Nat.div_add_mod (b ^ (2 ^ k)) d
  refine ⟨b ^ (2 ^ k) / d + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem prime_66035122177 : Nat.Prime 66035122177 := by
  refine lucas_primality 66035122177 (5 : ZMod 66035122177) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 66035122177) (b := 5) (e := 66035122176) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 66035122177 - 1 = [2 ^ 29, 3 ^ 1, 41 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (66035122177 - 1) / 2 = 33017561088 by norm_num]
      change ((5 : ℕ) : ZMod 66035122177) ^ 33017561088 ≠ 1
      rw [pow_cert (p := 66035122177) (b := 5) (e := 33017561088) (x := 66035122176)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 66035122177) (x := 66035122176) (by decide)
    · have heq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (66035122177 - 1) / 3 = 22011707392 by norm_num]
      change ((5 : ℕ) : ZMod 66035122177) ^ 22011707392 ≠ 1
      rw [pow_cert (p := 66035122177) (b := 5) (e := 22011707392) (x := 3971642300)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 66035122177) (x := 3971642300) (by decide)
    · have heq : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (66035122177 - 1) / 41 = 1610612736 by norm_num]
      change ((5 : ℕ) : ZMod 66035122177) ^ 1610612736 ≠ 1
      rw [pow_cert (p := 66035122177) (b := 5) (e := 1610612736) (x := 1017008365)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 66035122177) (x := 1017008365) (by decide)

private theorem prime_762236435955713 : Nat.Prime 762236435955713 := by
  refine lucas_primality 762236435955713 (3 : ZMod 762236435955713) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 762236435955713) (b := 3) (e := 762236435955712) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 762236435955713 - 1 = [2 ^ 38, 47 ^ 1, 59 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (762236435955713 - 1) / 2 = 381118217977856 by norm_num]
      change ((3 : ℕ) : ZMod 762236435955713) ^ 381118217977856 ≠ 1
      rw [pow_cert (p := 762236435955713) (b := 3) (e := 381118217977856) (x := 762236435955712)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 762236435955713) (x := 762236435955712) (by decide)
    · have heq : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (762236435955713 - 1) / 47 = 16217796509696 by norm_num]
      change ((3 : ℕ) : ZMod 762236435955713) ^ 16217796509696 ≠ 1
      rw [pow_cert (p := 762236435955713) (b := 3) (e := 16217796509696) (x := 578688231331000)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 762236435955713) (x := 578688231331000) (by decide)
    · have heq : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (762236435955713 - 1) / 59 = 12919261626368 by norm_num]
      change ((3 : ℕ) : ZMod 762236435955713) ^ 12919261626368 ≠ 1
      rw [pow_cert (p := 762236435955713) (b := 3) (e := 12919261626368) (x := 210324467989707)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 762236435955713) (x := 210324467989707) (by decide)

private theorem prime_31525197391593473 : Nat.Prime 31525197391593473 := by
  refine lucas_primality 31525197391593473 (3 : ZMod 31525197391593473) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 31525197391593473) (b := 3) (e := 31525197391593472) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 31525197391593473 - 1 = [2 ^ 52, 7 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (31525197391593473 - 1) / 2 = 15762598695796736 by norm_num]
      change ((3 : ℕ) : ZMod 31525197391593473) ^ 15762598695796736 ≠ 1
      rw [pow_cert (p := 31525197391593473) (b := 3) (e := 15762598695796736) (x := 31525197391593472)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 31525197391593473) (x := 31525197391593472) (by decide)
    · have heq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (31525197391593473 - 1) / 7 = 4503599627370496 by norm_num]
      change ((3 : ℕ) : ZMod 31525197391593473) ^ 4503599627370496 ≠ 1
      rw [pow_cert (p := 31525197391593473) (b := 3) (e := 4503599627370496) (x := 18687184652693299)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 31525197391593473) (x := 18687184652693299) (by decide)

private theorem prime_164552523184863182849 : Nat.Prime 164552523184863182849 := by
  refine lucas_primality 164552523184863182849 (3 : ZMod 164552523184863182849) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 164552523184863182849) (b := 3) (e := 164552523184863182848) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 164552523184863182849 - 1 = [2 ^ 53, 18269 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (164552523184863182849 - 1) / 2 = 82276261592431591424 by norm_num]
      change ((3 : ℕ) : ZMod 164552523184863182849) ^ 82276261592431591424 ≠ 1
      rw [pow_cert (p := 164552523184863182849) (b := 3) (e := 82276261592431591424) (x := 164552523184863182848)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 164552523184863182849) (x := 164552523184863182848) (by decide)
    · have heq : q = 18269 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (164552523184863182849 - 1) / 18269 = 9007199254740992 by norm_num]
      change ((3 : ℕ) : ZMod 164552523184863182849) ^ 9007199254740992 ≠ 1
      rw [pow_cert (p := 164552523184863182849) (b := 3) (e := 9007199254740992) (x := 116626740018888550517)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 164552523184863182849) (x := 116626740018888550517) (by decide)

private theorem prime_1150253644245186732097537 : Nat.Prime 1150253644245186732097537 := by
  refine lucas_primality 1150253644245186732097537 (10 : ZMod 1150253644245186732097537) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 1150253644245186732097537) (b := 10) (e := 1150253644245186732097536) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 1150253644245186732097537 - 1 = [2 ^ 61, 3 ^ 2, 43 ^ 1, 1289 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1150253644245186732097537 - 1) / 2 = 575126822122593366048768 by norm_num]
      change ((10 : ℕ) : ZMod 1150253644245186732097537) ^ 575126822122593366048768 ≠ 1
      rw [pow_cert (p := 1150253644245186732097537) (b := 10) (e := 575126822122593366048768) (x := 1150253644245186732097536)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1150253644245186732097537) (x := 1150253644245186732097536) (by decide)
    · have heq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1150253644245186732097537 - 1) / 3 = 383417881415062244032512 by norm_num]
      change ((10 : ℕ) : ZMod 1150253644245186732097537) ^ 383417881415062244032512 ≠ 1
      rw [pow_cert (p := 1150253644245186732097537) (b := 10) (e := 383417881415062244032512) (x := 1030911597666701395204223)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1150253644245186732097537) (x := 1030911597666701395204223) (by decide)
    · have heq : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1150253644245186732097537 - 1) / 43 = 26750084749888063537152 by norm_num]
      change ((10 : ℕ) : ZMod 1150253644245186732097537) ^ 26750084749888063537152 ≠ 1
      rw [pow_cert (p := 1150253644245186732097537) (b := 10) (e := 26750084749888063537152) (x := 959887773461429235446404)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1150253644245186732097537) (x := 959887773461429235446404) (by decide)
    · have heq : q = 1289 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1150253644245186732097537 - 1) / 1289 = 892361244565699559424 by norm_num]
      change ((10 : ℕ) : ZMod 1150253644245186732097537) ^ 892361244565699559424 ≠ 1
      rw [pow_cert (p := 1150253644245186732097537) (b := 10) (e := 892361244565699559424) (x := 446474827462781527723442)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1150253644245186732097537) (x := 446474827462781527723442) (by decide)

private theorem prime_8630789 : Nat.Prime 8630789 := by
  refine lucas_primality 8630789 (2 : ZMod 8630789) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 8630789) (b := 2) (e := 8630788) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 8630789 - 1 = [2 ^ 2, 19 ^ 2, 43 ^ 1, 139 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (8630789 - 1) / 2 = 4315394 by norm_num]
      change ((2 : ℕ) : ZMod 8630789) ^ 4315394 ≠ 1
      rw [pow_cert (p := 8630789) (b := 2) (e := 4315394) (x := 8630788)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 8630789) (x := 8630788) (by decide)
    · have heq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (8630789 - 1) / 19 = 454252 by norm_num]
      change ((2 : ℕ) : ZMod 8630789) ^ 454252 ≠ 1
      rw [pow_cert (p := 8630789) (b := 2) (e := 454252) (x := 2026166)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 8630789) (x := 2026166) (by decide)
    · have heq : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (8630789 - 1) / 43 = 200716 by norm_num]
      change ((2 : ℕ) : ZMod 8630789) ^ 200716 ≠ 1
      rw [pow_cert (p := 8630789) (b := 2) (e := 200716) (x := 4421418)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 8630789) (x := 4421418) (by decide)
    · have heq : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (8630789 - 1) / 139 = 62092 by norm_num]
      change ((2 : ℕ) : ZMod 8630789) ^ 62092 ≠ 1
      rw [pow_cert (p := 8630789) (b := 2) (e := 62092) (x := 3639410)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 8630789) (x := 3639410) (by decide)

private theorem prime_690463121 : Nat.Prime 690463121 := by
  refine lucas_primality 690463121 (3 : ZMod 690463121) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 690463121) (b := 3) (e := 690463120) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 690463121 - 1 = [2 ^ 4, 5 ^ 1, 8630789 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (690463121 - 1) / 2 = 345231560 by norm_num]
      change ((3 : ℕ) : ZMod 690463121) ^ 345231560 ≠ 1
      rw [pow_cert (p := 690463121) (b := 3) (e := 345231560) (x := 690463120)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 690463121) (x := 690463120) (by decide)
    · have heq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (690463121 - 1) / 5 = 138092624 by norm_num]
      change ((3 : ℕ) : ZMod 690463121) ^ 138092624 ≠ 1
      rw [pow_cert (p := 690463121) (b := 3) (e := 138092624) (x := 79979596)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 690463121) (x := 79979596) (by decide)
    · have heq : q = 8630789 := (Nat.prime_dvd_prime_iff_eq hq prime_8630789).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (690463121 - 1) / 8630789 = 80 by norm_num]
      change ((3 : ℕ) : ZMod 690463121) ^ 80 ≠ 1
      rw [pow_cert (p := 690463121) (b := 3) (e := 80) (x := 469654070)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 690463121) (x := 469654070) (by decide)

private theorem prime_1352523539625729346364243969 : Nat.Prime 1352523539625729346364243969 := by
  refine lucas_primality 1352523539625729346364243969 (3 : ZMod 1352523539625729346364243969) ?_ (fun q hq hd => ?_)
  · simpa using pow_cert (p := 1352523539625729346364243969) (b := 3) (e := 1352523539625729346364243968) (x := 1)
        (by decide +kernel) (by decide +kernel)
  · have hfac : 1352523539625729346364243969 - 1 = [2 ^ 75, 35801 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1352523539625729346364243969 - 1) / 2 = 676261769812864673182121984 by norm_num]
      change ((3 : ℕ) : ZMod 1352523539625729346364243969) ^ 676261769812864673182121984 ≠ 1
      rw [pow_cert (p := 1352523539625729346364243969) (b := 3) (e := 676261769812864673182121984) (x := 1352523539625729346364243968)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1352523539625729346364243969) (x := 1352523539625729346364243968) (by decide)
    · have heq : q = 35801 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hrd)
      subst q
      rw [show (1352523539625729346364243969 - 1) / 35801 = 37778931862957161709568 by norm_num]
      change ((3 : ℕ) : ZMod 1352523539625729346364243969) ^ 37778931862957161709568 ≠ 1
      rw [pow_cert (p := 1352523539625729346364243969) (b := 3) (e := 37778931862957161709568) (x := 677107053856004483161651748)
        (by decide +kernel) (by decide +kernel)]
      exact ne_one_of_residue (p := 1352523539625729346364243969) (x := 677107053856004483161651748) (by decide)

theorem excluded_layers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) {k : ℕ}
    (hk : k ∈ ({28, 36, 48, 52, 60, 74} : Finset ℕ))
    (he : n.factorization 257 % (2 * 2 ^ k) = 2 ^ k) : False := by
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (· ∉ ({257} : Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h257P := Nat.mem_primeFactors.mpr ⟨hz, h257, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h257P (by decide) hs
  have mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hd : q ∣ n) : q ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩⟩, hq257⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257 ^ e → q ∈ ({257} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, _, repeated_mem, _⟩ := facts hP hK E
  obtain ⟨unique_three, _, _, forbidden, _, child, _⟩ :=
    base_facts hP E (mem (by norm_num) (by decide) (by decide) h5)
      (mem (by norm_num) (by decide) (by decide) h19)
  have seed {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hd : q ∣ 257 ^ (2 ^ k) + 1) : q ∈ P := by
    apply repeated_mem q hq hq2 (by simpa using hq257)
    have d := (one_add_pow_dvd_of_odd_mul (z := 257) he)
    simpa only [add_comm] using (show q ∣ 257 ^ e + 1 from
      hd.trans (by simpa only [add_comm] using d))
  have spent_three {q : ℕ} (hq : q ∈ P) (hne : q ≠ 5) (hd : 3 ∣ q + 1) : False :=
    hne (unique_three q hq hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := seed prime_66035122177 (by decide) (by decide)
      (modular_witness (b := 257) (k := 28) (by decide +kernel))
    have h613 := child _ hq 613 (by norm_num) (by decide) (by decide) (by decide)
    have h307 := child _ h613 307 (by norm_num) (by decide) (by decide) (by decide)
    exact forbidden _ h307 11 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact spent_three (seed prime_762236435955713 (by decide) (by decide)
      (modular_witness (b := 257) (k := 36) (by decide +kernel))) (by decide) (by decide)
  · exact spent_three (seed prime_31525197391593473 (by decide) (by decide)
      (modular_witness (b := 257) (k := 48) (by decide +kernel))) (by decide) (by decide)
  · exact spent_three (seed prime_164552523184863182849 (by decide) (by decide)
      (modular_witness (b := 257) (k := 52) (by decide +kernel))) (by decide) (by decide)
  · have hq := seed prime_1150253644245186732097537 (by decide) (by decide)
      (modular_witness (b := 257) (k := 60) (by decide +kernel))
    exact forbidden _ hq 690463121 prime_690463121 (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact spent_three (seed prime_1352523539625729346364243969 (by decide) (by decide)
      (modular_witness (b := 257) (k := 74) (by decide +kernel))) (by decide) (by decide)

end OMA.Erdos1052Layers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H4_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
    (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
      padicValNat 2 n % (16 * r) ≠ 8 * r) →
    33554432 ∣ n.factorization 257 →
    padicValNat 2 (n.factorization 257) < 75 →
    padicValNat 2 (n.factorization 257) ∉ ({28, 36, 48, 52, 60, 74} : Finset ℕ) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
    (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
      padicValNat 2 n % (16 * r) ≠ 8 * r) →
    2 ^ 75 ∣ n.factorization 257 → padicValNat 2 n ≤ A

private theorem exact_residue {e k : ℕ} (hd : 2 ^ k ∣ e) (hnd : ¬ 2 * 2 ^ k ∣ e) :
    e % (2 * 2 ^ k) = 2 ^ k := by
  obtain ⟨t, rfl⟩ := hd
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · exfalso
    apply hnd
    refine ⟨t / 2, ?_⟩
    have ht := Nat.mod_add_div t 2
    rw [h, zero_add] at ht
    nlinarith only [congrArg ((2 ^ k : ℕ) * ·) ht]
  · have ht := Nat.mod_add_div t 2
    rw [h] at ht
    have he : 2 ^ k * t = 2 ^ k + (2 * 2 ^ k) * (t / 2) := by
      nth_rw 1 [← ht]
      ring
    rw [he, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have : 0 < (2 ^ k : ℕ) := by positivity
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he32 ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151 h223 h1783 hc hr h25
  by_cases hlarge : 2 ^ 75 ∣ n.factorization 257
  · exact (hB n hn hu ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151
      h223 h1783 hc hr hlarge).trans (le_max_right _ _)
  have hne : n.factorization 257 ≠ 0 := fun he => hlarge (he ▸ dvd_zero _)
  have val_iff (j : ℕ) : 2 ^ j ∣ n.factorization 257 ↔
      j ≤ padicValNat 2 (n.factorization 257) :=
    padicValNat_dvd_iff_le_of_ne_one (by decide) hne
  have hsmall : padicValNat 2 (n.factorization 257) < 75 :=
    Nat.lt_of_not_ge fun h => hlarge ((val_iff 75).2 h)
  have hremaining : padicValNat 2 (n.factorization 257) ∉ ({28, 36, 48, 52, 60, 74} : Finset ℕ) := by
    intro hk
    let k := padicValNat 2 (n.factorization 257)
    have hd : 2 ^ k ∣ n.factorization 257 := (val_iff k).2 le_rfl
    have hnd : ¬ 2 * 2 ^ k ∣ n.factorization 257 := by
      rw [mul_comm, ← pow_succ]
      exact fun h => Nat.not_succ_le_self k ((val_iff (k + 1)).1 h)
    exact OMA.Erdos1052Layers.excluded_layers hn hu h5 h19 hk (exact_residue hd hnd)
  exact (hA n hn hu he32 ha16 ha24 h3 h5 h7 hn13 h19 h31 hn37 hn61 hn127 hn151
    h223 h1783 hc hr h25 hsmall hremaining).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H4_R1
