import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R3.H1 (Lucas-Kummer cofactor invariance).
-- With n = p * q + i and 2 * i < p, the base-p last digits are 2 * i (of 2 * n) and i (of n),
-- and the remaining parts are 2 * q and q. Mathlib's Lucas step
-- Choose.choose_modEq_choose_mod_mul_choose_div_nat gives
-- choose (2 * n) n = choose (2 * i) i * choose (2 * q) q mod p, and p does not divide
-- choose (2 * i) i because p does not divide (2 * i)! when 2 * i < p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3.H1 := by
  intro p q i hp h2i
  have hfact : Fact p.Prime := Fact.mk hp
  have hpos := hp.pos
  have hL := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * (p * q + i)) (p * q + i) p hfact
  have hsplit : 2 * (p * q + i) = 2 * i + p * (2 * q) := by ring
  have e1 : 2 * (p * q + i) % p = 2 * i := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2i]
  have e2 : 2 * (p * q + i) / p = 2 * q := by
    rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h2i, zero_add]
  have e3 : (p * q + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e4 : (p * q + i) / p = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [e1, e2, e3, e4] at hL
  have hci : ¬ p ∣ (2 * i).choose i := by
    intro hd
    have hid := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
    have hf : p ∣ (2 * i).factorial := by
      rw [← hid]
      exact (hd.mul_right _).mul_right _
    have := (Nat.Prime.dvd_factorial hp).mp hf
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    hL.dvd_iff dvd_rfl, hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exact (hci h).elim
    · exact h
  · intro h
    exact Or.inr h
