import OMAStatements.S_oeis_a284181
import Mathlib

/-!
# OEIS A284181: Barker's conjectures for the x-axis (left edge to origin, base 2) of Rule 813: the conjectured package is inconsistent

The generating-function identity determines the sequence completely.  Comparing the
coefficients of `X ^ 0, …, X ^ 13` on both sides gives, one after the other,

  `a 0, …, a 13 = 1, 2, 5, 10, 23, 47, 87, 171, 381, 766, 1407, 2751, 6111, 12287`.

But the claimed recurrence at `n = 13` evaluates to `12271` instead of `12287`.
So the conjunction of the claims is false, whatever the sequence is.
-/

open OMA.S_oeis_a284181 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284181.main) := by
  rintro ⟨hgf, hX⟩
  -- from here on the sequence is an arbitrary function `f`
  generalize a = f at hgf hX
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2))) =
      C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-16 : ℤ) * (S * X ^ 4) + C (16 : ℤ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : ((1 + X + 3 * X ^ 2 + 5 * X ^ 3 - 3 * X ^ 4 + 8 * X ^ 5 - 8 * X ^ 6 + 4 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 + 16 * X ^ 13 - 16 * X ^ 14) : PowerSeries ℤ) =
      (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (5 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (-3 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (8 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (-8 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (2 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 13 : PowerSeries ℤ) * C (16 : ℤ) + (X ^ 14 : PowerSeries ℤ) * C (-16 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  -- read off the coefficients one at a time
  have v0 : f 0 = 1 := by
    have h := congrArg (coeff 0) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp at h
    first | omega
  have v1 : f 1 = 2 := by
    have h := congrArg (coeff 1) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0] at h
    first | omega
  have v2 : f 2 = 5 := by
    have h := congrArg (coeff 2) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v1] at h
    first | omega
  have v3 : f 3 = 10 := by
    have h := congrArg (coeff 3) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v2] at h
    first | omega
  have v4 : f 4 = 23 := by
    have h := congrArg (coeff 4) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0, v3] at h
    first | omega
  have v5 : f 5 = 47 := by
    have h := congrArg (coeff 5) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0, v1, v4] at h
    first | omega
  have v6 : f 6 = 87 := by
    have h := congrArg (coeff 6) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v1, v2, v5] at h
    first | omega
  have v7 : f 7 = 171 := by
    have h := congrArg (coeff 7) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v2, v3, v6] at h
    first | omega
  have v8 : f 8 = 381 := by
    have h := congrArg (coeff 8) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v3, v4, v7] at h
    first | omega
  have v9 : f 9 = 766 := by
    have h := congrArg (coeff 9) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v4, v5, v8] at h
    first | omega
  have v10 : f 10 = 1407 := by
    have h := congrArg (coeff 10) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v5, v6, v9] at h
    first | omega
  have v11 : f 11 = 2751 := by
    have h := congrArg (coeff 11) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v6, v7, v10] at h
    first | omega
  have v12 : f 12 = 6111 := by
    have h := congrArg (coeff 12) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v7, v8, v11] at h
    first | omega
  have v13 : f 13 = 12287 := by
    have h := congrArg (coeff 13) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v8, v9, v12] at h
    first | omega
  -- the claimed recurrence at `n = 13` contradicts these values
  have hr := hX 13 (by first | decide )
  norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] at hr
