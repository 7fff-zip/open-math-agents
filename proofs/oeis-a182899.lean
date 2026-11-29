import OMAStatements.S_oeis_a182899
import Mathlib

open PowerSeries

set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a182899_ode (T G : ℚ⟦X⟧)
    (r_T_0 : -1 + T - X * T - X ^ 2 * T - X ^ 3 * T ^ 2 = 0)
    (r_G_0 : G - 2 * X * G - X ^ 2 * G - 2 * X ^ 3 * G - 2 * X ^ 3 * T + X ^ 4 * G = 0)
    (hM : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) ≠ 0) :
    X * ((d⁄dX ℚ) G) - X * G - 4 * X ^ 2 * ((d⁄dX ℚ) G) + X ^ 2 * G - 6 * X ^ 3 + 2 * X ^ 3 * ((d⁄dX ℚ) G) + 2 * X ^ 4 + 11 * X ^ 4 * G - 2 * X ^ 5 + 11 * X ^ 5 * ((d⁄dX ℚ) G) + 3 * X ^ 6 * G + 2 * X ^ 7 * ((d⁄dX ℚ) G) - 7 * X ^ 7 * G - 4 * X ^ 8 * ((d⁄dX ℚ) G) + 2 * X ^ 8 * G + X ^ 9 * ((d⁄dX ℚ) G) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d3 : (d⁄dX ℚ) (3 : ℚ⟦X⟧) = 0 := by
    rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d6 : (d⁄dX ℚ) (6 : ℚ⟦X⟧) = 0 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm]; exact derivative_C
  have r_T_1 : ((d⁄dX ℚ) T) - T - X * ((d⁄dX ℚ) T) - 2 * X * T - X ^ 2 * ((d⁄dX ℚ) T) - 3 * X ^ 2 * T ^ 2 - 2 * X ^ 3 * T * ((d⁄dX ℚ) T) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_T_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : ((d⁄dX ℚ) G) - 2 * G - 2 * X * ((d⁄dX ℚ) G) - 2 * X * G - X ^ 2 * ((d⁄dX ℚ) G) - 6 * X ^ 2 * G - 6 * X ^ 2 * T - 2 * X ^ 3 * ((d⁄dX ℚ) G) + 4 * X ^ 3 * G - 2 * X ^ 3 * ((d⁄dX ℚ) T) + X ^ 4 * ((d⁄dX ℚ) G) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6] at h'
    push_cast at h'
    linear_combination h'
  have key : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T) * (X * ((d⁄dX ℚ) G) - X * G - 4 * X ^ 2 * ((d⁄dX ℚ) G) + X ^ 2 * G - 6 * X ^ 3 + 2 * X ^ 3 * ((d⁄dX ℚ) G) + 2 * X ^ 4 + 11 * X ^ 4 * G - 2 * X ^ 5 + 11 * X ^ 5 * ((d⁄dX ℚ) G) + 3 * X ^ 6 * G + 2 * X ^ 7 * ((d⁄dX ℚ) G) - 7 * X ^ 7 * G - 4 * X ^ 8 * ((d⁄dX ℚ) G) + 2 * X ^ 8 * G + X ^ 9 * ((d⁄dX ℚ) G)) = 0 := by
    linear_combination (-X ^ 4 + 7 * X ^ 5 - 14 * X ^ 6 + 5 * X ^ 7 + 2 * X ^ 7 * T - 11 * X ^ 8 - 12 * X ^ 8 * T + 46 * X ^ 9 + 18 * X ^ 9 * T - 5 * X ^ 10 - 4 * X ^ 10 * T - 7 * X ^ 11 + 36 * X ^ 11 * T - 55 * X ^ 12 - 60 * X ^ 12 * T - 10 * X ^ 13 - 14 * X ^ 13 * T + 7 * X ^ 14 - 60 * X ^ 14 * T + 13 * X ^ 15 + 36 * X ^ 15 * T + 2 * X ^ 16 - 4 * X ^ 16 * T - 5 * X ^ 17 + 18 * X ^ 17 * T + X ^ 18 - 12 * X ^ 18 * T + 2 * X ^ 19 * T) * r_G_1 + (-2 * X ^ 7 + 12 * X ^ 8 - 18 * X ^ 9 + 4 * X ^ 10 - 36 * X ^ 11 + 60 * X ^ 12 + 14 * X ^ 13 + 60 * X ^ 14 - 36 * X ^ 15 + 4 * X ^ 16 - 18 * X ^ 17 + 12 * X ^ 18 - 2 * X ^ 19) * r_T_1 + (-X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6 + 10 * X ^ 7 + 2 * X ^ 7 * T - 36 * X ^ 8 - 6 * X ^ 8 * T + 6 * X ^ 9 + 2 * X ^ 9 * T - 3 * X ^ 10 - 24 * X ^ 10 * T + 66 * X ^ 11 + 50 * X ^ 11 * T + 8 * X ^ 12 + 14 * X ^ 12 * T - 6 * X ^ 13 + 70 * X ^ 13 * T - 23 * X ^ 14 - 48 * X ^ 14 * T - 2 * X ^ 15 + 6 * X ^ 15 * T + 9 * X ^ 16 - 30 * X ^ 16 * T - 2 * X ^ 17 + 22 * X ^ 17 * T - 4 * X ^ 18 * T) * r_G_0 + (-6 * X ^ 6 + 32 * X ^ 7 - 42 * X ^ 8 + 8 * X ^ 9 - 60 * X ^ 10 + 80 * X ^ 11 + 14 * X ^ 12 + 40 * X ^ 13 - 12 * X ^ 14 + 6 * X ^ 16 - 8 * X ^ 17 + 2 * X ^ 18) * r_T_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a182899_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem OMA.a182899_crec (G : ℚ⟦X⟧)
    (ode : X * ((d⁄dX ℚ) G) - X * G - 4 * X ^ 2 * ((d⁄dX ℚ) G) + X ^ 2 * G - 6 * X ^ 3 + 2 * X ^ 3 * ((d⁄dX ℚ) G) + 2 * X ^ 4 + 11 * X ^ 4 * G - 2 * X ^ 5 + 11 * X ^ 5 * ((d⁄dX ℚ) G) + 3 * X ^ 6 * G + 2 * X ^ 7 * ((d⁄dX ℚ) G) - 7 * X ^ 7 * G - 4 * X ^ 8 * ((d⁄dX ℚ) G) + 2 * X ^ 8 * G + X ^ 9 * ((d⁄dX ℚ) G) = 0) (k : ℕ) :
    ((k : ℚ) + 8) * coeff (k + 8) G + (-4*(k : ℚ) - 29) * coeff (k + 7) G + (2*(k : ℚ) + 13) * coeff (k + 6) G + (11*(k : ℚ) + 55) * coeff (k + 4) G + (2*(k : ℚ) + 7) * coeff (k + 2) G + (-4*(k : ℚ) - 11) * coeff (k + 1) G + ((k : ℚ) + 2) * coeff (k) G = 0 := by
  have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have k6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
  have k7 : (7 : ℚ⟦X⟧) = C (7 : ℚ) := (map_ofNat C 7).symm
  have k11 : (11 : ℚ⟦X⟧) = C (11 : ℚ) := (map_ofNat C 11).symm
  have e : (X * (d⁄dX ℚ) G) * X ^ 0 - (4 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) - G * X ^ 1 + (2 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) + G * X ^ 2 + (11 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 4) + (11 : ℚ⟦X⟧) * (G * X ^ 4) + (2 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 6) + (3 : ℚ⟦X⟧) * (G * X ^ 6) - (4 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 7) - (7 : ℚ⟦X⟧) * (G * X ^ 7) + (X * (d⁄dX ℚ) G) * X ^ 8 + (2 : ℚ⟦X⟧) * (G * X ^ 8) - (2 : ℚ⟦X⟧) * (1 * X ^ 5) + (2 : ℚ⟦X⟧) * (1 * X ^ 4) - (6 : ℚ⟦X⟧) * (1 * X ^ 3) = 0 := by
    have h := ode
    try simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul]
    linear_combination h
  rw [k2, k3, k4, k6, k7, k11] at e
  have hc := congrArg (coeff (k + 8)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a182899_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 8 := by omega
  have s1 : k + 8 - 1 = k + 7 := by omega
  have c2 : (2 : ℕ) ≤ k + 8 := by omega
  have s2 : k + 8 - 2 = k + 6 := by omega
  have c3 : (3 : ℕ) ≤ k + 8 := by omega
  have s3 : k + 8 - 3 = k + 5 := by omega
  have c4 : (4 : ℕ) ≤ k + 8 := by omega
  have s4 : k + 8 - 4 = k + 4 := by omega
  have c5 : (5 : ℕ) ≤ k + 8 := by omega
  have s5 : k + 8 - 5 = k + 3 := by omega
  have c6 : (6 : ℕ) ≤ k + 8 := by omega
  have s6 : k + 8 - 6 = k + 2 := by omega
  have c7 : (7 : ℕ) ≤ k + 8 := by omega
  have s7 : k + 8 - 7 = k + 1 := by omega
  have c8 : (8 : ℕ) ≤ k + 8 := by omega
  have s8 : k + 8 - 8 = k := by omega
  have t0 : ¬ (k + 8 = 0) := by omega
  have t1 : ¬ (k + 7 = 0) := by omega
  have t2 : ¬ (k + 6 = 0) := by omega
  have t3 : ¬ (k + 5 = 0) := by omega
  have t4 : ¬ (k + 4 = 0) := by omega
  have t5 : ¬ (k + 3 = 0) := by omega
  have t6 : ¬ (k + 2 = 0) := by omega
  have t7 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, c5, s5, c6, s6, c7, s7, c8, s8, t0, t1, t2, t3, t4, t5, t6, t7, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182899.main := by
  intro T G h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  have hM : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) ≠ 0 := by
    have e : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) = X ^ 3 * (-1 + 5 * X - 5 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 3 * T - 9 * X ^ 4 - 8 * X ^ 4 * T + 11 * X ^ 5 + 4 * X ^ 5 * T + 9 * X ^ 6 + 6 * X ^ 7 + 22 * X ^ 7 * T - 3 * X ^ 8 - 3 * X ^ 9 + 4 * X ^ 9 * T + X ^ 10 - 8 * X ^ 10 * T + 2 * X ^ 11 * T) := by ring
    rw [e]
    apply mul_ne_zero (pow_ne_zero _ X_ne_zero)
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero] at h2
    norm_num at h2
  have ode := OMA.a182899_ode T G (by linear_combination h1) (by linear_combination h2) hM
  have hc := OMA.a182899_crec G ode k
  have zm8 : k + 8 - 8 = k := by omega
  have zm7 : k + 8 - 7 = k + 1 := by omega
  have zm6 : k + 8 - 6 = k + 2 := by omega
  have zm4 : k + 8 - 4 = k + 4 := by omega
  have zm2 : k + 8 - 2 = k + 6 := by omega
  have zm1 : k + 8 - 1 = k + 7 := by omega
  rw [zm8, zm7, zm6, zm4, zm2, zm1]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc
