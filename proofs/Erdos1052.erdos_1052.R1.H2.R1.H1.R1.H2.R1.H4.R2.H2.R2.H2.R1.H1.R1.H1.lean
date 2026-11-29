import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- An odd multiple of 128 in the exponent of 23 forces 53 into the excluded range.
-- The ambient reduction and its small-prime exclusion are due to 7fff-zip.
-- FactorDB records the factor of 23^128+1 (https://factordb.com/index.php?id=1100000000008439480).
-- Both divisibility and primality are checked in Lean below.
namespace Whalen23Exponent128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 2000000 in
private theorem certificate_prime : Nat.Prime 179130288069377 := by
  refine lucas_primality 179130288069377 (3 : ZMod 179130288069377) ?_ (fun q hq hd => ?_)
  · rw [show 179130288069377 - 1 = 179130288069376 by norm_num]
    reduce_mod_char
  · have e : 179130288069377 - 1 = [2^8,7^1,3313^1,3919^1,7699^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (179130288069377 - 1) / 2 = 89565144034688 by norm_num]
      have r : (3 : ZMod 179130288069377) ^ 89565144034688 = (179130288069376 : ZMod 179130288069377) := by reduce_mod_char
      rw [r]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (179130288069377 - 1) / 7 = 25590041152768 by norm_num]
      have r : (3 : ZMod 179130288069377) ^ 25590041152768 = (93911009659744 : ZMod 179130288069377) := by reduce_mod_char
      rw [r]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (179130288069377 - 1) / 3313 = 54068906752 by norm_num]
      have r : (3 : ZMod 179130288069377) ^ 54068906752 = (163548059847628 : ZMod 179130288069377) := by reduce_mod_char
      rw [r]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (179130288069377 - 1) / 3919 = 45708162304 by norm_num]
      have r : (3 : ZMod 179130288069377) ^ 45708162304 = (114123588019386 : ZMod 179130288069377) := by reduce_mod_char
      rw [r]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (179130288069377 - 1) / 7699 = 23266695424 by norm_num]
      have r : (3 : ZMod 179130288069377) ^ 23266695424 = (143540878972498 : ZMod 179130288069377) := by reduce_mod_char
      rw [r]
      decide

private theorem close_factor {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hrn : r ∣ n) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ 1 + r ^ n.factorization r) : q ∣ n := by
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, h.2.ne'⟩
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hrmem)
  rw [prod_eq_two_mul h] at hprod
  exact (hq.dvd_mul.mp hprod).resolve_left hq2

theorem no_candidate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 256 = 128) : 53 ∣ n := by
  have hsquare := ((hu 23).mpr rfl).2.2
  have h23n : 23 ∣ n := (show 23 ∣ 23^2 by decide).trans hsquare
  have hforce : 179130288069377 ∣ 1 + 23 ^ n.factorization 23 :=
    (show 179130288069377 ∣ 1 + 23 ^ 128 by decide +kernel).trans
      (one_add_pow_dvd_of_odd_mul (e0 := 128) he)
  have hqn := close_factor h (by decide : Nat.Prime 23) h23n certificate_prime (by decide) hforce
  have hlo := certificate_prime.factorization_pos_of_dvd h.2.ne' hqn
  have hhi : ¬2 ≤ n.factorization 179130288069377 := by
    intro hh
    have eq := (hu 179130288069377).mp
      ⟨certificate_prime, by decide, (certificate_prime.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩
    omega
  have heq : n.factorization 179130288069377 = 1 := by omega
  apply close_factor h certificate_prime hqn (by decide : Nat.Prime 53) (by decide)
  rw [heq, pow_one]
  decide

end Whalen23Exponent128

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hu _ _ _ _ he _ _ _ _ _ _ hex
  exact False.elim (hex 53 (by decide) (by decide) (by decide)
    (Whalen23Exponent128.no_candidate h hu he))
