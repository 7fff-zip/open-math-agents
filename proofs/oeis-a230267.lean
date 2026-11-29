import OMAStatements.S_oeis_a230267

open OMA.S_oeis_a230267 PowerSeries

theorem a230267_d2_eq (m : ℕ) : d2 m = d2 (m % 6) := by
  unfold d2
  rw [show m % 3 = m % 6 % 3 by omega, show m % 2 = m % 6 % 2 by omega, Nat.mod_mod,
    show ((m : ℤ) % 3) = ((m % 6 : ℕ) : ℤ) % 3 by omega, show ((m : ℤ) % 6) = ((m % 6 : ℕ) : ℤ) % 6 by omega]

theorem a230267_key (m : ℕ) : d2 (m + 6) + d2 (m + 5) = d2 (m + 3) + d2 (m + 2) := by
  rw [a230267_d2_eq (m + 6), a230267_d2_eq (m + 5), a230267_d2_eq (m + 3), a230267_d2_eq (m + 2),
    show (m + 6) % 6 = m % 6 by omega, show (m + 5) % 6 = (m % 6 + 5) % 6 by omega,
    show (m + 3) % 6 = (m % 6 + 3) % 6 by omega, show (m + 2) % 6 = (m % 6 + 2) % 6 by omega]
  have hr : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize m % 6 = r at hr ⊢
  interval_cases r <;> decide

theorem a230267_rec6 (n : ℕ) : a (n + 6) - a (n + 5) - a (n + 4) + a (n + 2) + a (n + 1) - a n = 0 := by
  cases n with
  | zero => decide
  | succ k =>
    have e1 : a (k + 7) = a (k + 6) + d (k + 7) := rfl
    have e2 : a (k + 5) = a (k + 4) + d (k + 5) := rfl
    have e3 : a (k + 4) = a (k + 3) + d (k + 4) := rfl
    have e4 : a (k + 2) = a (k + 1) + d (k + 2) := rfl
    have f1 : d (k + 7) = d (k + 6) + d2 (k + 7) := rfl
    have f2 : d (k + 6) = d (k + 5) + d2 (k + 6) := rfl
    have f3 : d (k + 4) = d (k + 3) + d2 (k + 4) := rfl
    have f4 : d (k + 3) = d (k + 2) + d2 (k + 3) := rfl
    have hk := a230267_key (k + 1)
    simp only [show k + 1 + 6 = k + 7 by ring, show k + 1 + 5 = k + 6 by ring, show k + 1 + 3 = k + 4 by ring,
      show k + 1 + 2 = k + 3 by ring, show k + 1 + 4 = k + 5 by ring, show k + 1 + 1 = k + 2 by ring] at hk ⊢
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a230267.main := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => a n) with hA
  have h1 : A * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      A - A * X ^ 1 - A * X ^ 2 + A * X ^ 4 + A * X ^ 5 - A * X ^ 6 := by ring
  have h2 : (X : PowerSeries ℤ) * (X ^ 3 - 2 * X ^ 2 + 2 * X + 1) =
      X ^ 4 - X ^ 3 - X ^ 3 + X ^ 2 + X ^ 2 + X ^ 1 := by ring
  rw [h1, h2]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hA,
    PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [a, d, d2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := a230267_rec6 m
    simp only [show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega,
      show 5 ≤ m + 6 by omega, show 6 ≤ m + 6 by omega, if_true, show m + 6 - 1 = m + 5 by omega,
      show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
      show m + 6 - 6 = m by omega, show m + 6 ≠ 4 by omega, show m + 6 ≠ 3 by omega,
      show m + 6 ≠ 2 by omega, show m + 6 ≠ 1 by omega, if_false, sub_zero, add_zero]
    linarith
