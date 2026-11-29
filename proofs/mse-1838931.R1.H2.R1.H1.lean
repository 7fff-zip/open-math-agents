import OMAReductions.R_mse_1838931_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_1838931_R1_H2_R1.H1 := by
  intro p q hp h5 _ _ h
  haveI : Fact p.Prime := ⟨hp⟩
  have h7 : 7 ≤ p := by
    have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
    omega
  have hrec (a : ℕ) (ha : a < p) : ((p-a).factorial : ZMod p) = (-(a : ZMod p))*((p-(a+1)).factorial : ZMod p) := by
    have hh : p-a = (p-(a+1))+1 := by omega
    rw [hh, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    rw [← hh, Nat.cast_sub (by omega : a ≤ p), ZMod.natCast_self, zero_sub]
  have hw := ZMod.wilsons_lemma p
  rw [hrec 1 (by omega), hrec 2 (by omega)] at hw
  norm_num at hw
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hsix : (6 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rcases h with hd|hc
  · refine ⟨p-3,by omega,by omega,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    apply mul_left_cancel₀ htwo
    have hx := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hx
    linear_combination hx - hw
  · refine ⟨p-4,by omega,by omega,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    apply mul_left_cancel₀ hsix
    have hx := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    push_cast at hx
    rw [hrec 3 (by omega)] at hw
    linear_combination hx + hw
