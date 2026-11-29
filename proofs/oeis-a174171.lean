import OMAStatements.S_oeis_a174171
import Mathlib

open PowerSeries

theorem OMA.a174171_DP : (d⁄dX ℚ) (1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) =
    -2 - 14 * X + 12 * X ^ 2 + 16 * X ^ 3 := by
  have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have h7 : (7 : ℚ⟦X⟧) = C (7 : ℚ) := (map_ofNat C 7).symm
  have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  rw [h2, h7, h4]
  simp only [map_sub, map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X,
    derivative_one, smul_eq_mul, mul_zero, add_zero, mul_one]
  simp only [← h2, ← h7, ← h4]
  push_cast
  ring

/-- Coefficient form of `2 P S' = P' S` for a square root `S` of `P`. -/
theorem OMA.a174171_srec (S : ℚ⟦X⟧)
    (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4) (k : ℕ) :
    2 * (coeff (k + 6) S * ((k : ℚ) + 6)) - 4 * (coeff (k + 5) S * ((k : ℚ) + 5))
      - 14 * (coeff (k + 4) S * ((k : ℚ) + 4)) + 8 * (coeff (k + 3) S * ((k : ℚ) + 3))
      + 8 * (coeff (k + 2) S * ((k : ℚ) + 2)) =
    -(2 * coeff (k + 5) S) - 14 * coeff (k + 4) S + 12 * coeff (k + 3) S
      + 16 * coeff (k + 2) S := by
  have hD : (d⁄dX ℚ) (S ^ 2) = 2 * S * (d⁄dX ℚ) S := by
    rw [derivative_pow]; simp
  have key : 2 * (1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) * (d⁄dX ℚ) S =
      (-2 - 14 * X + 12 * X ^ 2 + 16 * X ^ 3) * S := by
    rw [← OMA.a174171_DP, ← hS, hD]; ring
  have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have k8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
  have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
  have k14 : (14 : ℚ⟦X⟧) = C (14 : ℚ) := (map_ofNat C 14).symm
  have k16 : (16 : ℚ⟦X⟧) = C (16 : ℚ) := (map_ofNat C 16).symm
  have e1 : 2 * (1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) * (d⁄dX ℚ) S =
      (2 : ℚ⟦X⟧) * ((d⁄dX ℚ) S * X ^ 0) - (4 : ℚ⟦X⟧) * ((d⁄dX ℚ) S * X ^ 1)
        - (14 : ℚ⟦X⟧) * ((d⁄dX ℚ) S * X ^ 2) + (8 : ℚ⟦X⟧) * ((d⁄dX ℚ) S * X ^ 3)
        + (8 : ℚ⟦X⟧) * ((d⁄dX ℚ) S * X ^ 4) := by ring
  have e2 : (-2 - 14 * X + 12 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) * S =
      -((2 : ℚ⟦X⟧) * (S * X ^ 0)) - (14 : ℚ⟦X⟧) * (S * X ^ 1) + (12 : ℚ⟦X⟧) * (S * X ^ 2)
        + (16 : ℚ⟦X⟧) * (S * X ^ 3) := by ring
  rw [e1, e2, k2, k4, k8, k12, k14, k16] at key
  have hc := congrArg (coeff (k + 5)) key
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_derivative] at hc
  have c1 : (1 : ℕ) ≤ k + 5 := by omega
  have c2 : (2 : ℕ) ≤ k + 5 := by omega
  have c3 : (3 : ℕ) ≤ k + 5 := by omega
  have c4 : (4 : ℕ) ≤ k + 5 := by omega
  have s1 : k + 5 - 1 = k + 4 := by omega
  have s2 : k + 5 - 2 = k + 3 := by omega
  have s3 : k + 5 - 3 = k + 2 := by omega
  have s4 : k + 5 - 4 = k + 1 := by omega
  simp only [c1, c2, c3, c4, s1, s2, s3, s4, zero_le, if_true, Nat.sub_zero] at hc
  push_cast at hc
  linarith

/-- For `j ≥ 1`, the coefficient of `G` is `-1/2` times a coefficient of `S`. -/
theorem OMA.a174171_g (S G : ℚ⟦X⟧) (hG : 2 * X ^ 2 * G = 1 - X - 2 * X ^ 2 - S) (j : ℕ)
    (hj : 1 ≤ j) : 2 * coeff j G = -coeff (j + 2) S := by
  have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have e1 : 2 * X ^ 2 * G = (2 : ℚ⟦X⟧) * (G * X ^ 2) := by ring
  have e2 : (1 - X - 2 * X ^ 2 - S : ℚ⟦X⟧) =
      1 * X ^ 0 - 1 * X ^ 1 - (2 : ℚ⟦X⟧) * (1 * X ^ 2) - S := by ring
  rw [e1, e2, k2] at hG
  have hc := congrArg (coeff (j + 2)) hG
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one] at hc
  have c1 : (1 : ℕ) ≤ j + 2 := by omega
  have c2 : (2 : ℕ) ≤ j + 2 := by omega
  have t0 : ¬ (j + 2 = 0) := by omega
  have t1 : ¬ (j + 2 - 1 = 0) := by omega
  have t2 : ¬ (j = 0) := by omega
  have s2 : j + 2 - 2 = j := by omega
  simp only [c1, c2, s2, t0, t1, t2, zero_le, if_true, if_false, Nat.sub_zero] at hc
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a174171.main := by
  intro S G hS _ hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hc := OMA.a174171_srec S hS k
  have g4 := OMA.a174171_g S G hG (k + 4) (by omega)
  have g3 := OMA.a174171_g S G hG (k + 3) (by omega)
  have g2 := OMA.a174171_g S G hG (k + 2) (by omega)
  have g1 := OMA.a174171_g S G hG (k + 1) (by omega)
  have g0 : (k : ℚ) * (2 * coeff k G) = (k : ℚ) * (-coeff (k + 2) S) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [OMA.a174171_g S G hG k h]
  have s1 : k + 4 - 1 = k + 3 := by omega
  have s2 : k + 4 - 2 = k + 2 := by omega
  have s3 : k + 4 - 3 = k + 1 := by omega
  have s4 : k + 4 - 4 = k := by omega
  rw [s1, s2, s3, s4]
  rw [show k + 4 + 2 = k + 6 by ring] at g4
  rw [show k + 3 + 2 = k + 5 by ring] at g3
  rw [show k + 2 + 2 = k + 4 by ring] at g2
  rw [show k + 1 + 2 = k + 3 by ring] at g1
  push_cast
  linear_combination (((k : ℚ) + 6) / 2) * g4 + ((-9 - 2 * (k : ℚ)) / 2) * g3
    + ((-21 - 7 * (k : ℚ)) / 2) * g2 + ((6 + 4 * (k : ℚ)) / 2) * g1 + 2 * g0 - (1 / 4) * hc
