import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R2
import Mathlib

private lemma two_pow_five_mul_mod (k : ℕ) : (2 ^ 5) ^ k % 31 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R2.H1 := by
  intro q r hqp hr3 h32 hr hbad
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h32)
  have hfac : 2 ^ (1 + q).factorization 2 * r = 1 + q := by
    rw [← hr]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h25 : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv5
    simpa using this
  have h95 : 95 ≤ q := by nlinarith
  set v := (1 + q).factorization 2
  have h2v : 2 ^ v % 31 = 2 ^ (v % 5) % 31 := by
    have hsplit : 2 ^ v = 2 ^ (v % 5) * (2 ^ 5) ^ (v / 5) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hsplit, Nat.mul_mod, two_pow_five_mul_mod, mul_one, Nat.mod_mod]
  have hq1 : (1 + q) % 31 = 1 := by
    rw [← hfac, Nat.mul_mod, h2v, ← Nat.mul_mod]
    exact hbad
  have h31q : 31 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hqp).mp h31q with h | h <;> omega
