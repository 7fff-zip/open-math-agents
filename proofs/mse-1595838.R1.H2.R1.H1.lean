import OMAReductions.R_mse_1595838_R1_H2_R1
import Mathlib

private theorem totBound (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _), Nat.totient_prime_pow_succ hp, pow_succ p k]
    have hpos : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    by_cases he : p = 2
    · subst p
      have ha := ih.2 hpa
      constructor
      · simp only [Nat.reduceSub, mul_one, mul_pow]
        have hs : 2^k * 2 ≤ 2*(2^k)^2 := by nlinarith [Nat.mul_self_le_mul_self hpos, Nat.mul_le_mul_left (2^k) hpos]
        calc
          _ ≤ (2*(2^k)^2)*a.totient^2 := Nat.mul_le_mul hs ha
          _ = _ := by ring
      · intro h
        exact False.elim (h (dvd_mul_of_dvd_left (dvd_mul_left 2 (2^k)) a))
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hsub : p - 1 + 1 = p := by omega
      have hbase : p ≤ (p-1)^2 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ p-1 by omega), Nat.mul_le_mul_left (p-1) (show 2 ≤ p-1 by omega)]
      have hs : p^k*p ≤ (p^k*(p-1))^2 := by
        rw [mul_pow]; apply Nat.mul_le_mul _ hbase
        simpa [pow_two] using Nat.mul_le_mul_left (p^k) hpos
      constructor
      · calc
          _ ≤ (p^k*(p-1))^2 * (2*a.totient^2) := Nat.mul_le_mul hs ih.1
          _ = _ := by ring
      · intro h
        have ha := ih.2 (fun hd => h (dvd_mul_of_dvd_right hd _))
        simpa only [mul_pow] using Nat.mul_le_mul hs ha

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1.H1 := by
  intro n m hn hm
  have hm' := Nat.fib_mono (show 2*n+1 ≤ m by omega)
  rw [Nat.fib_two_mul_add_one] at hm'
  have hn' : Nat.fib n < Nat.fib (n+1) := Nat.fib_lt_fib_succ (by omega)
  by_contra! h
  have hsq := Nat.pow_le_pow_left (h.trans (Nat.totient_le _)) 2
  have hsq' := Nat.pow_lt_pow_left hn' (by decide : (2 : ℕ) ≠ 0)
  have hB := (totBound (Nat.fib m)).1
  omega

