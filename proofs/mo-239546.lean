import OMAStatements.S_mo_239546
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239546.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  let n := N + 2
  let m := n * n
  have hn : 1 < (n : ℝ) := by dsimp [n]; norm_cast; omega
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnm : n ≤ m := by exact Nat.le_mul_self n
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le hn0 (by exact_mod_cast hnm)
  have hL := Real.log_pos hn
  have hmL : Real.log (m : ℝ) = 2 * Real.log n := by
    simp [m, Real.log_mul hn0.ne' hn0.ne', two_mul]
  obtain ⟨T, hT⟩ := exists_nat_gt (max (m : ℝ)
    (4 * n + 2 * Real.log n * Nat.primeCounting (m - 1)))
  have hmT : (m : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hnT : (n : ℝ) < T := lt_of_le_of_lt (by exact_mod_cast hnm) hmT
  have hnN : N ≤ n := by dsimp [n]; omega
  have lo := (hN n hnN (T / (n : ℝ)) ((one_lt_div hn0).2 hnT)).1
  have up := (hN m (hnN.trans hnm) (T / (m : ℝ)) ((one_lt_div hm0).2 hmT)).2
  simp only [div_mul_cancel₀ _ hn0.ne', Nat.floor_natCast] at lo
  simp only [sub_add_cancel, div_mul_cancel₀ _ hm0.ne', Nat.floor_natCast, hmL] at up
  have h₁ := (div_le_iff₀ hL).1 lo
  have h₂ := (le_div_iff₀ (show 0 < 2 * Real.log n by positivity)).1 up
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn0.ne'] at h₁
  have h₃ := lt_of_le_of_lt (le_max_right _ _) hT
  nlinarith [mul_nonneg (show 0 ≤ (Nat.primeCounting (n - 1) : ℝ) by positivity) hL.le]
