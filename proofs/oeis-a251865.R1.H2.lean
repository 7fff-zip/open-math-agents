import OMAReductions.R_oeis_a251865_R1
import Mathlib

theorem a251865_sq_form (m : ℕ) (hm : m % 8 = 3 ∨ m % 8 = 5) :
    ∃ b : ℤ, ¬ (2 : ℤ) ∣ b ∧ (m : ℤ) ^ 2 = 1 + 2 ^ 3 * b := by
  have hq := Nat.div_add_mod m 8
  set q := m / 8
  rcases hm with h | h
  · refine ⟨2 * (4 * (q : ℤ) ^ 2 + 3 * q) + 1, by omega, ?_⟩
    rw [← hq, h]; push_cast; ring
  · refine ⟨2 * (4 * (q : ℤ) ^ 2 + 5 * q + 1) + 1, by omega, ?_⟩
    rw [← hq, h]; push_cast; ring

theorem a251865_order_sq (m n : ℕ) (hm : m % 8 = 3 ∨ m % 8 = 5) :
    orderOf ((m : ZMod (2 ^ (n + 3))) ^ 2) = 2 ^ n := by
  obtain ⟨b, hb, hsq⟩ := a251865_sq_form m hm
  have key := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by norm_num) (by norm_num) b
    (by exact_mod_cast hb) n
  have hc : ((m : ZMod (2 ^ (n + 3))) ^ 2) = 1 + ((2 : ℕ) : ZMod (2 ^ (n + 3))) ^ 3 * (b : ZMod (2 ^ (n + 3))) := by
    have := congrArg (fun z : ℤ => (z : ZMod (2 ^ (n + 3)))) hsq
    push_cast at this ⊢
    linear_combination this
  rw [hc]
  exact key

theorem OMA.solution : OMA.R_oeis_a251865_R1.H2 := by
  intro m j hm hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  have : NeZero (2 ^ (n + 3)) := ⟨by positivity⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← ArithmeticFunction.carmichael_eq_exponent',
    ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega), show n + 3 - 2 = n + 1 by omega]
  have hsq := a251865_order_sq m n hm
  apply orderOf_eq_prime_pow
  · intro h
    rcases n with _ | n
    · simp only [pow_zero, pow_one] at h
      have h' : ((m : ℕ) : ZMod (2 ^ (0 + 3))) = ((1 : ℕ) : ZMod (2 ^ (0 + 3))) := by
        rw [h]; simp
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      norm_num at h'
      omega
    · have h2 : ((m : ZMod (2 ^ (n + 1 + 3))) ^ 2) ^ 2 ^ n = 1 := by
        rw [← pow_mul, ← pow_succ']; exact h
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hsq] at this
      have := Nat.le_of_dvd (by positivity) this
      have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self n)
      omega
  · rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, pow_mul, ← hsq, pow_orderOf_eq_one]
