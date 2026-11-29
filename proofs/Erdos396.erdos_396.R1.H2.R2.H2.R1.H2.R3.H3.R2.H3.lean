import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic

open Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R2.H3 := by
  intro n p L hp _ hn j hj
  obtain ⟨hj₁, hjL⟩ := Finset.mem_Icc.mp hj
  have divides : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hn
  have size : 2 ≤ p ^ j := hp.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj₁)
  have pos : 0 < p ^ j := by omega
  have remzero : (n % p ^ j + 1) % p ^ j = 0 := by
    rw [Nat.add_comm (n % p ^ j) 1, Nat.add_mod_mod, Nat.add_comm 1 n]
    exact Nat.mod_eq_zero_of_dvd divides
  have ltmod := Nat.mod_lt n pos
  have atLeast : p ^ j ≤ n % p ^ j + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero remzero)
  omega
