import OMAStatements.S_mo_184460

open MeasureTheory Set Filter Topology Real

namespace OMA_mo_184460_Aux

/-! ### Section 1: Elementary hyperbolic and polynomial inequalities -/

private lemma poly_P2_nonneg {X Y : ℝ} (hX : 1 ≤ X) (hY : X ^ 2 ≤ Y) :
    0 ≤ 4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by
  set a : ℝ := X - 1
  set Z : ℝ := Y ^ 2
  set w : ℝ := Z - X ^ 4
  have ha : 0 ≤ a := sub_nonneg.mpr hX
  have hw : 0 ≤ w := by
    have hX0 : 0 ≤ X := by linarith
    have hsq : (X ^ 2) ^ 2 ≤ Y ^ 2 := sq_le_sq' (by nlinarith) hY
    simp only [w, Z]; nlinarith
  have hZ : Z = X ^ 4 + w := by dsimp [w]; ring
  have hXeq : X = 1 + a := by dsimp [a]; ring
  have h_w :
      4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) =
      (4 * X * (X ^ 4) ^ 2 * (X ^ 2 + 1) + (X ^ 6 - 1) ^ 2 * (X ^ 6 + 1) -
        X ^ 3 * (X ^ 4 + 1) ^ 2 * (X ^ 6 + 1)) +
      (3 * X ^ 14 - 3 * X ^ 13 - 4 * X ^ 9 - 2 * X ^ 8 +
        6 * X ^ 7 + 7 * X ^ 5 - 2 * X ^ 3 - X ^ 2) * w +
      (4 * X * (X ^ 2 + 1) + 3 * X ^ 10 - 3 * X ^ 9 - 2 * X ^ 5 - X ^ 4 - X ^ 3) * w ^ 2 +
      (X ^ 6 - X ^ 5) * w ^ 3 := by
    have hY4 : Y ^ 4 = Z ^ 2 := by dsimp [Z]; ring
    rw [hY4, show Y ^ 2 = Z from rfl, hZ]; ring
  rw [h_w, hXeq]
  have hc0 : 0 ≤ 4 * (1 + a) * ((1 + a) ^ 4) ^ 2 * ((1 + a) ^ 2 + 1) +
      ((1 + a) ^ 6 - 1) ^ 2 * ((1 + a) ^ 6 + 1) -
      (1 + a) ^ 3 * ((1 + a) ^ 4 + 1) ^ 2 * ((1 + a) ^ 6 + 1) := by
    have h : 4 * (1 + a) * ((1 + a) ^ 4) ^ 2 * ((1 + a) ^ 2 + 1) +
        ((1 + a) ^ 6 - 1) ^ 2 * ((1 + a) ^ 6 + 1) -
        (1 + a) ^ 3 * ((1 + a) ^ 4 + 1) ^ 2 * ((1 + a) ^ 6 + 1) =
        8 * a ^ 2 + 38 * a ^ 4 + 730 * a ^ 5 + 3455 * a ^ 6 + 9248 * a ^ 7 +
        16901 * a ^ 8 + 22828 * a ^ 9 + 23705 * a ^ 10 + 19283 * a ^ 11 +
        12349 * a ^ 12 + 6186 * a ^ 13 + 2380 * a ^ 14 + 680 * a ^ 15 +
        136 * a ^ 16 + 17 * a ^ 17 + a ^ 18 := by ring
    rw [h]; positivity
  have hc1 : 0 ≤ 3 * (1 + a) ^ 14 - 3 * (1 + a) ^ 13 - 4 * (1 + a) ^ 9 -
      2 * (1 + a) ^ 8 + 6 * (1 + a) ^ 7 + 7 * (1 + a) ^ 5 -
      2 * (1 + a) ^ 3 - (1 + a) ^ 2 := by
    have h : 3 * (1 + a) ^ 14 - 3 * (1 + a) ^ 13 - 4 * (1 + a) ^ 9 -
        2 * (1 + a) ^ 8 + 6 * (1 + a) ^ 7 + 7 * (1 + a) ^ 5 -
        2 * (1 + a) ^ 3 - (1 + a) ^ 2 =
        4 + 20 * a + 28 * a ^ 2 + 64 * a ^ 3 + 459 * a ^ 4 + 1662 * a ^ 5 +
        3511 * a ^ 6 + 4994 * a ^ 7 + 5110 * a ^ 8 + 3857 * a ^ 9 +
        2145 * a ^ 10 + 858 * a ^ 11 + 234 * a ^ 12 + 39 * a ^ 13 + 3 * a ^ 14 := by ring
    rw [h]; positivity
  have hc2 : 0 ≤ 4 * (1 + a) * ((1 + a) ^ 2 + 1) + 3 * (1 + a) ^ 10 - 3 * (1 + a) ^ 9 -
      2 * (1 + a) ^ 5 - (1 + a) ^ 4 - (1 + a) ^ 3 := by
    have h : 4 * (1 + a) * ((1 + a) ^ 2 + 1) + 3 * (1 + a) ^ 10 - 3 * (1 + a) ^ 9 -
        2 * (1 + a) ^ 5 - (1 + a) ^ 4 - (1 + a) ^ 3 =
        4 + 2 * a + 10 * a ^ 2 + 87 * a ^ 3 + 241 * a ^ 4 + 376 * a ^ 5 +
        378 * a ^ 6 + 252 * a ^ 7 + 108 * a ^ 8 + 27 * a ^ 9 + 3 * a ^ 10 := by ring
    rw [h]; positivity
  have hc3 : 0 ≤ (1 + a) ^ 6 - (1 + a) ^ 5 := by
    have h : (1 + a) ^ 6 - (1 + a) ^ 5 = a * (1 + a) ^ 5 := by ring
    rw [h]; positivity
  positivity

private lemma poly_P1_nonneg {X Y : ℝ} (hX : 1 ≤ X) (hY1 : 1 ≤ Y) (hY2 : Y ≤ X ^ 2) :
    0 ≤ 4 * X ^ 3 * Y ^ 3 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by
  set a : ℝ := X - 1
  set b : ℝ := Y - 1
  have ha : 0 ≤ a := sub_nonneg.mpr hX
  have hb : 0 ≤ b := sub_nonneg.mpr hY1
  have hba : b ≤ 2 * a + a ^ 2 := by
    have : X ^ 2 - 1 = 2 * a + a ^ 2 := by dsimp [a]; ring
    linarith
  have hXeq : X = 1 + a := by dsimp [a]; ring
  have hYeq : Y = 1 + b := by dsimp [b]; ring
  rw [hXeq, hYeq]
  have h_exp :
      4 * (1 + a) ^ 3 * (1 + b) ^ 3 * ((1 + a) ^ 2 + 1) +
        ((1 + a) ^ 2 * (1 + b) ^ 2 - 1) ^ 2 * ((1 + a) ^ 2 * (1 + b) ^ 2 + 1) -
        (1 + a) ^ 3 * ((1 + b) ^ 2 + 1) ^ 2 * ((1 + a) ^ 2 * (1 + b) ^ 2 + 1) =
      (8 * a ^ 2 + 16 * a ^ 3 + 14 * a ^ 4 + 6 * a ^ 5 + a ^ 6) +
      (8 * a + 36 * a ^ 2 + 68 * a ^ 3 + 66 * a ^ 4 + 32 * a ^ 5 + 6 * a ^ 6) * b +
      (-4 - 4 * a + 40 * a ^ 2 + 120 * a ^ 3 + 139 * a ^ 4 + 74 * a ^ 5 + 15 * a ^ 6) * b ^ 2 +
      (-8 - 16 * a + 36 * a ^ 2 + 144 * a ^ 3 + 176 * a ^ 4 + 96 * a ^ 5 + 20 * a ^ 6) * b ^ 3 +
      (-4 - 2 * a + 46 * a ^ 2 + 125 * a ^ 3 + 139 * a ^ 4 + 73 * a ^ 5 + 15 * a ^ 6) * b ^ 4 +
      (6 * a + 30 * a ^ 2 + 60 * a ^ 3 + 60 * a ^ 4 + 30 * a ^ 5 + 6 * a ^ 6) * b ^ 5 +
      (a + 5 * a ^ 2 + 10 * a ^ 3 + 10 * a ^ 4 + 5 * a ^ 5 + a ^ 6) * b ^ 6 := by ring
  rw [h_exp]
  have h1 : 4 * b ^ 2 ≤ 4 * b * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * b by positivity); linarith
  have h2 : 4 * a * b ^ 2 ≤ 4 * a * b * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * a * b by positivity); linarith
  have hba2 : b ^ 2 ≤ (2 * a + a ^ 2) ^ 2 := sq_le_sq' (by linarith [hb, ha, sq_nonneg a]) hba
  have h3 : 8 * b ^ 3 ≤ 8 * b * (2 * a + a ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hba2 (show 0 ≤ 8 * b by positivity); linarith
  have h4 : 16 * a * b ^ 3 ≤ 16 * a * b ^ 2 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 16 * a * b ^ 2 by positivity); linarith
  have h5 : 4 * b ^ 4 ≤ 4 * b ^ 3 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * b ^ 3 by positivity); linarith
  have h5b : 8 * a * b ^ 3 ≤ 8 * a * b * (2 * a + a ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hba2 (show 0 ≤ 8 * a * b by positivity); linarith
  have h6 : 2 * a * b ^ 4 ≤ 2 * a * b ^ 3 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 2 * a * b ^ 3 by positivity); linarith
  have hsq : 8 * a ^ 2 * b ≤ 8 * a ^ 2 + 8 * a ^ 2 * b ^ 2 := by
    have : 0 ≤ 8 * a ^ 2 * (b - 1 / 2) ^ 2 + 6 * a ^ 2 := by positivity
    linarith
  have hrem : 0 ≤ (16 * a ^ 3 + 14 * a ^ 4 + 6 * a ^ 5 + a ^ 6) +
      (26 * a ^ 4 + 24 * a ^ 5 + 6 * a ^ 6) * b +
      (104 * a ^ 3 + 139 * a ^ 4 + 74 * a ^ 5 + 15 * a ^ 6) * b ^ 2 +
      (28 * a ^ 2 + 142 * a ^ 3 + 176 * a ^ 4 + 96 * a ^ 5 + 20 * a ^ 6) * b ^ 3 +
      (46 * a ^ 2 + 125 * a ^ 3 + 139 * a ^ 4 + 73 * a ^ 5 + 15 * a ^ 6) * b ^ 4 +
      (6 * a + 30 * a ^ 2 + 60 * a ^ 3 + 60 * a ^ 4 + 30 * a ^ 5 + 6 * a ^ 6) * b ^ 5 +
      (a + 5 * a ^ 2 + 10 * a ^ 3 + 10 * a ^ 4 + 5 * a ^ 5 + a ^ 6) * b ^ 6 := by positivity
  linarith

private lemma exp_cosh_ge_cosh_add {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Real.cosh (M + u) ≤ Real.exp u * Real.cosh M := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
  have h1 : Real.exp (-(M + u)) = Real.exp (-M) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  have h2 : 0 ≤ (Real.exp u - Real.exp (-u)) * Real.exp (-M) := by
    have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    positivity
  linarith

private lemma exp_sinh_le_sinh_add {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Real.exp M * Real.sinh u ≤ Real.sinh (M + u) := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add]
  have h1 : Real.exp (-(M + u)) = Real.exp (-M) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  have h2 : 0 ≤ (Real.exp M - Real.exp (-M)) * Real.exp (-u) := by
    have : Real.exp (-M) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
    positivity
  linarith

private lemma test1_case_01 {k M u : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hMu : (1 - k) * u ≤ (1 + k) * M) :
    Real.cosh u ^ 2 ≤
      Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
        Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
  set X : ℝ := Real.exp M
  set Y : ℝ := Real.exp u
  have hX : 1 ≤ X := Real.one_le_exp hM
  have hY : 1 ≤ Y := Real.one_le_exp hu
  have hXpos : 0 < X := Real.exp_pos M
  have hYpos : 0 < Y := Real.exp_pos u
  have hcoshM : Real.cosh M = (X ^ 2 + 1) / (2 * X) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [hXpos.ne']; try ring
  have hcoshMu : Real.cosh (M + u) = (X ^ 2 * Y ^ 2 + 1) / (2 * X * Y) := by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_neg, Real.exp_add]
    field_simp [hXpos.ne', hYpos.ne']; try ring
  have hsinhMu : Real.sinh (M + u) = (X ^ 2 * Y ^ 2 - 1) / (2 * X * Y) := by
    rw [Real.sinh_eq, Real.exp_add, Real.exp_neg, Real.exp_add]
    field_simp [hXpos.ne', hYpos.ne']; try ring
  have hcoshu : Real.cosh u = (Y ^ 2 + 1) / (2 * Y) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [hYpos.ne']; try ring
  have h_ekM : Real.exp (-M) ≤ Real.exp (-k * M) := Real.exp_le_exp.mpr (by nlinarith)
  have h_expM_inv : Real.exp (-M) = X⁻¹ := Real.exp_neg M
  have hden : 0 < 4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by positivity
  by_cases hYX : Y ≤ X ^ 2
  · have h1 : 1 ≤ Real.exp (k * u) := Real.one_le_exp (by positivity)
    have h_step :
        1 * Real.cosh M / Real.cosh (M + u) + Real.exp (-M) * Real.sinh (M + u) ^ 2 ≤
        Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
          Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
      gcongr
    refine le_trans ?_ h_step
    rw [one_mul, hcoshM, hcoshMu, hsinhMu, hcoshu, h_expM_inv]
    rw [← sub_nonneg]
    have h_eq :
        (X ^ 2 + 1) / (2 * X) / ((X ^ 2 * Y ^ 2 + 1) / (2 * X * Y)) +
          X⁻¹ * ((X ^ 2 * Y ^ 2 - 1) / (2 * X * Y)) ^ 2 - ((Y ^ 2 + 1) / (2 * Y)) ^ 2 =
        (4 * X ^ 3 * Y ^ 3 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
          X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1)) /
          (4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1)) := by
      field_simp [hXpos.ne', hYpos.ne', (show 0 < X ^ 2 * Y ^ 2 + 1 by positivity).ne']
      try ring
    rw [h_eq]
    exact div_nonneg (poly_P1_nonneg hX hY hYX) hden.le
  · push_neg at hYX
    have hku : u - 2 * M ≤ k * u := by nlinarith
    have h1 : Real.exp (u - 2 * M) ≤ Real.exp (k * u) := Real.exp_le_exp.mpr hku
    have h_step :
        Real.exp (u - 2 * M) * Real.cosh M / Real.cosh (M + u) +
          Real.exp (-M) * Real.sinh (M + u) ^ 2 ≤
        Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
          Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
      gcongr
    refine le_trans ?_ h_step
    have h_eu2M : Real.exp (u - 2 * M) = Y / X ^ 2 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, show (2 : ℝ) * M = M + M by ring,
        Real.exp_add, ← sq, div_eq_mul_inv]
    rw [h_eu2M, hcoshM, hcoshMu, hsinhMu, hcoshu, h_expM_inv]
    rw [← sub_nonneg]
    have h_eq :
        Y / X ^ 2 * ((X ^ 2 + 1) / (2 * X)) / ((X ^ 2 * Y ^ 2 + 1) / (2 * X * Y)) +
          X⁻¹ * ((X ^ 2 * Y ^ 2 - 1) / (2 * X * Y)) ^ 2 - ((Y ^ 2 + 1) / (2 * Y)) ^ 2 =
        (4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
          X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1)) /
          (4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1)) := by
      field_simp [hXpos.ne', hYpos.ne', (show 0 < X ^ 2 * Y ^ 2 + 1 by positivity).ne']
      try ring
    rw [h_eq]
    exact div_nonneg (poly_P2_nonneg hX hYX.le) hden.le

private lemma test1_case_12 {k M u : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Real.cosh u ^ 2 ≤
      Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
        Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
  have h1 : 1 ≤ Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) := by
    rw [one_le_div (Real.cosh_pos (M + u))]
    calc Real.cosh (M + u) ≤ Real.exp u * Real.cosh M := exp_cosh_ge_cosh_add hM hu
      _ ≤ Real.exp (k * u) * Real.cosh M := by
          gcongr; nlinarith
  have h2 : Real.sinh u ^ 2 ≤ Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
    have hsh : Real.exp M * Real.sinh u ≤ Real.sinh (M + u) := exp_sinh_le_sinh_add hM hu
    have hsh0 : 0 ≤ Real.exp M * Real.sinh u := by
      have : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
      positivity
    have hsq : Real.exp (2 * M) * Real.sinh u ^ 2 ≤ Real.sinh (M + u) ^ 2 := by
      have : (Real.exp M * Real.sinh u) ^ 2 ≤ Real.sinh (M + u) ^ 2 :=
        sq_le_sq' (by linarith) hsh
      rw [mul_pow, ← Real.exp_nat_mul] at this
      simpa using this
    have hek : Real.exp (-2 * M) ≤ Real.exp (-k * M) := Real.exp_le_exp.mpr (by nlinarith)
    calc Real.sinh u ^ 2 = Real.exp (-2 * M) * (Real.exp (2 * M) * Real.sinh u ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
          gcongr
  have hid : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq u; linarith
  linarith

private lemma test1_case_ge3 {k M u : ℝ} (hk3 : 3 ≤ k) (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Real.cosh u ^ 2 ≤
      Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
        Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
  have h1 : Real.cosh u ^ 2 ≤ Real.exp (2 * u) := by
    have hc : Real.cosh u ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      linarith
    have : Real.cosh u ^ 2 ≤ Real.exp u ^ 2 := sq_le_sq' (by linarith [Real.cosh_pos u]) hc
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
  have h2 : Real.cosh (M + u) ≤ Real.exp u * Real.cosh M := exp_cosh_ge_cosh_add hM hu
  have h3 : Real.cosh (M + u) * Real.cosh u ^ 2 ≤ Real.exp (k * u) * Real.cosh M := by
    calc Real.cosh (M + u) * Real.cosh u ^ 2
        ≤ (Real.exp u * Real.cosh M) * Real.exp (2 * u) := by
          gcongr
      _ = Real.exp (3 * u) * Real.cosh M := by
          rw [mul_right_comm, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (k * u) * Real.cosh M := by
          have : 3 * u ≤ k * u := by nlinarith
          gcongr
  have h4 : Real.cosh u ^ 2 ≤ Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) := by
    rw [le_div_iff₀ (Real.cosh_pos (M + u))]
    linarith
  have h5 : 0 ≤ Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by positivity
  linarith

private lemma test1_case_23_small {k M u : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hu15 : u ≤ 3 / 2) (hMtanh : k * Real.tanh M ≤ 1) :
    Real.cosh u ^ 2 ≤
      Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) +
        Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
  have h1 : Real.exp u ≤ Real.exp (k * u) * Real.cosh M / Real.cosh (M + u) := by
    rw [le_div_iff₀ (Real.cosh_pos (M + u))]
    calc Real.exp u * Real.cosh (M + u)
        ≤ Real.exp u * (Real.exp u * Real.cosh M) := by
          gcongr; exact exp_cosh_ge_cosh_add hM hu
      _ = Real.exp (2 * u) * Real.cosh M := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (k * u) * Real.cosh M := by
          have : 2 * u ≤ k * u := by nlinarith
          gcongr
  have hM_exp : 1 / 2 ≤ Real.exp (-M) := by
    have ht : Real.tanh M ≤ 1 / 2 := by nlinarith
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos M)] at ht
    rw [Real.sinh_eq, Real.cosh_eq] at ht
    have hpos : 0 < Real.exp M := Real.exp_pos M
    have h_inv : Real.exp (-M) = (Real.exp M)⁻¹ := Real.exp_neg M
    have h3 : Real.exp M ^ 2 ≤ 3 := by
      rw [h_inv] at ht
      have hmul := mul_le_mul_of_nonneg_left ht hpos.le
      field_simp [hpos.ne'] at hmul
      nlinarith
    have h4 : Real.exp M ≤ 2 := by nlinarith
    rw [h_inv, one_div]
    exact (inv_le_inv₀ (by norm_num) hpos).mpr h4
  have h2 : (1 / 2) * Real.sinh u ^ 2 ≤ Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by
    have hsh : Real.exp M * Real.sinh u ≤ Real.sinh (M + u) := exp_sinh_le_sinh_add hM hu
    have hsh0 : 0 ≤ Real.exp M * Real.sinh u := by
      have : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
      positivity
    have hsq : Real.exp (2 * M) * Real.sinh u ^ 2 ≤ Real.sinh (M + u) ^ 2 := by
      have : (Real.exp M * Real.sinh u) ^ 2 ≤ Real.sinh (M + u) ^ 2 :=
        sq_le_sq' (by linarith) hsh
      rw [mul_pow, ← Real.exp_nat_mul] at this
      simpa using this
    have hek : Real.exp (-3 * M) ≤ Real.exp (-k * M) := Real.exp_le_exp.mpr (by nlinarith)
    calc (1 / 2) * Real.sinh u ^ 2
        ≤ Real.exp (-M) * Real.sinh u ^ 2 := by gcongr
      _ = Real.exp (-3 * M) * (Real.exp (2 * M) * Real.sinh u ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-k * M) * Real.sinh (M + u) ^ 2 := by gcongr
  have h3 : 1 + (1 / 2) * Real.sinh u ^ 2 ≤ Real.exp u := by
    set t : ℝ := Real.exp u
    have ht1 : 1 ≤ t := Real.one_le_exp hu
    have ht7 : t ≤ 7 := by
      have h_e : Real.exp (3 / 2 : ℝ) ≤ 7 := by
        have h1 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp (3 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h4 : Real.exp (3 / 2 : ℝ) ^ 2 < 27 := by
          rw [h2, h3]
          have : Real.exp (1 : ℝ) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          linarith
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      exact le_trans (Real.exp_le_exp.mpr hu15) h_e
    have htpos : 0 < t := Real.exp_pos u
    rw [Real.sinh_eq, Real.exp_neg]
    have hinv : t⁻¹ ^ 2 ≤ 1 := by
      have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      nlinarith [inv_nonneg.mpr htpos.le]
    nlinarith [mul_inv_cancel₀ htpos.ne']
  have hid : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq u; linarith
  linarith

/-! ### Section 2: Integrals of `exp(± k t) cosh t` and `exp(± k t) sinh t` and `F(k, L1, L2) ≥ 0` -/

private noncomputable def Cp (k L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, Real.exp (k * x) * Real.cosh x
private noncomputable def Sp (k L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, Real.exp (k * x) * Real.sinh x
private noncomputable def Cm (k L : ℝ) : ℝ := ∫ y in (0 : ℝ)..L, Real.exp (-k * y) * Real.cosh y
private noncomputable def Sm (k L : ℝ) : ℝ := ∫ y in (0 : ℝ)..L, Real.exp (-k * y) * Real.sinh y

private lemma hasDerivAt_Cp (k L : ℝ) : HasDerivAt (Cp k) (Real.exp (k * L) * Real.cosh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh) _ _)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh).continuousAt

private lemma hasDerivAt_Sp (k L : ℝ) : HasDerivAt (Sp k) (Real.exp (k * L) * Real.sinh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh) _ _)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh).continuousAt

private lemma hasDerivAt_Cm (k L : ℝ) : HasDerivAt (Cm k) (Real.exp (-k * L) * Real.cosh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh) _ _)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh).continuousAt

private lemma hasDerivAt_Sm (k L : ℝ) : HasDerivAt (Sm k) (Real.exp (-k * L) * Real.sinh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh) _ _)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_sinh).continuousAt

private lemma Cp_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Cp k L :=
  intervalIntegral.integral_nonneg hL fun x _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

private lemma Sp_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Sp k L :=
  intervalIntegral.integral_nonneg hL fun x hx =>
    mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hx.1)

private lemma Cm_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Cm k L :=
  intervalIntegral.integral_nonneg hL fun y _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

private lemma Sm_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Sm k L :=
  intervalIntegral.integral_nonneg hL fun y hy =>
    mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hy.1)

private lemma Cm_pos (k : ℝ) {L : ℝ} (hL : 0 < L) : 0 < Cm k L :=
  intervalIntegral.integral_pos hL
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_cosh).continuousOn
    (fun y _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    ⟨0, ⟨le_rfl, hL.le⟩, by positivity⟩

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * t) * c) t := by
  have h1 : HasDerivAt (fun x => c * x) (c * 1) t := (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_exp (c * t)).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  have := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

private lemma strictMono_tanh' : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_tanh' x).deriv]; positivity

private lemma continuous_Cp (k : ℝ) : Continuous (Cp k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Cp k x).continuousAt

private lemma continuous_Sp (k : ℝ) : Continuous (Sp k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Sp k x).continuousAt

private lemma continuous_Cm (k : ℝ) : Continuous (Cm k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Cm k x).continuousAt

private lemma continuous_Sm (k : ℝ) : Continuous (Sm k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Sm k x).continuousAt

/-- Exact ODE identities for `Cm, Sm` and `Cp, Sp`. -/
private lemma exp_cosh_eq_Sm_sub_kCm (k L : ℝ) :
    Real.exp (-k * L) * Real.cosh L = 1 + Sm k L - k * Cm k L := by
  let g : ℝ → ℝ := fun t => Real.exp (-k * t) * Real.cosh t - (1 + Sm k t - k * Cm k t)
  have hg0 : g 0 = 0 := by simp [g, Sm, Cm]
  have hderiv : ∀ t, HasDerivAt g 0 t := fun t => by
    have h2 := (hasDerivAt_exp_mul (-k) t).mul (Real.hasDerivAt_cosh t)
    have h3 : HasDerivAt (fun x => 1 + Sm k x - k * Cm k x)
        (0 + Real.exp (-k * t) * Real.sinh t - k * (Real.exp (-k * t) * Real.cosh t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).sub ((hasDerivAt_Cm k t).const_mul k)
    exact (h2.sub h3).congr_deriv (by ring)
  have hconst : g L = g 0 := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) L 0
  linarith [hconst, hg0]

private lemma exp_sinh_eq_Cm_sub_kSm (k L : ℝ) :
    Real.exp (-k * L) * Real.sinh L = Cm k L - k * Sm k L := by
  let g : ℝ → ℝ := fun t => Real.exp (-k * t) * Real.sinh t - (Cm k t - k * Sm k t)
  have hg0 : g 0 = 0 := by simp [g, Sm, Cm]
  have hderiv : ∀ t, HasDerivAt g 0 t := fun t => by
    have h2 := (hasDerivAt_exp_mul (-k) t).mul (Real.hasDerivAt_sinh t)
    have h3 : HasDerivAt (fun x => Cm k x - k * Sm k x)
        (Real.exp (-k * t) * Real.cosh t - k * (Real.exp (-k * t) * Real.sinh t)) t :=
      (hasDerivAt_Cm k t).sub ((hasDerivAt_Sm k t).const_mul k)
    exact (h2.sub h3).congr_deriv (by ring)
  have hconst : g L = g 0 := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) L 0
  linarith [hconst, hg0]

private lemma exp_cosh_eq_Sp_add_kCp (k L : ℝ) :
    Real.exp (k * L) * Real.cosh L = 1 + Sp k L + k * Cp k L := by
  have := exp_cosh_eq_Sm_sub_kCm (-k) L
  simp only [neg_neg, neg_mul, sub_neg_eq_add] at this
  simpa [Sp, Cp, Sm, Cm] using this

private lemma exp_sinh_eq_Cp_add_kSp (k L : ℝ) :
    Real.exp (k * L) * Real.sinh L = Cp k L + k * Sp k L := by
  have := exp_sinh_eq_Cm_sub_kSm (-k) L
  simp only [neg_neg, neg_mul, sub_neg_eq_add] at this
  simpa [Sp, Cp, Sm, Cm] using this

private lemma exp_cosh_sub_integral_le_sinh {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    Cm k t * Real.cosh t - Sm k t * Real.sinh t ≤ Real.sinh t := by
  have h_int : Cm k t * Real.cosh t - Sm k t * Real.sinh t =
      ∫ y in (0 : ℝ)..t, Real.exp (-k * y) * Real.cosh (t - y) := by
    have hsub : ∀ y, Real.exp (-k * y) * Real.cosh (t - y) =
        Real.cosh t * (Real.exp (-k * y) * Real.cosh y) -
          Real.sinh t * (Real.exp (-k * y) * Real.sinh y) := fun y => by
      rw [Real.cosh_sub]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.cosh t * (Real.exp (-k * y) * Real.cosh y)).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun y => Real.sinh t * (Real.exp (-k * y) * Real.sinh y)).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Cm, Sm]; ring
  rw [h_int]
  calc ∫ y in (0 : ℝ)..t, Real.exp (-k * y) * Real.cosh (t - y)
      ≤ ∫ y in (0 : ℝ)..t, Real.cosh (t - y) := by
        apply intervalIntegral.integral_mono_on ht
          ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.cosh (t - y)).intervalIntegrable 0 t)
          ((by fun_prop : Continuous fun y => Real.cosh (t - y)).intervalIntegrable 0 t)
        intro y hy
        have he : Real.exp (-k * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
        nlinarith [Real.cosh_pos (t - y)]
    _ = Real.sinh t := by
        have hF : ∀ y, HasDerivAt (fun x => -Real.sinh (t - x)) (Real.cosh (t - y)) y := fun y => by
          have hsub : HasDerivAt (fun x => t - x) (-1) y :=
            ((hasDerivAt_const y t).sub (hasDerivAt_id y)).congr_deriv (by ring)
          exact (((Real.hasDerivAt_sinh (t - y)).comp y hsub).neg).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
          ((by fun_prop : Continuous fun y => Real.cosh (t - y)).intervalIntegrable 0 t)]
        simp

/-- `2 S + S^2 ≥ C^2` for any `0 ≤ h(t) ≤ 1` on `[0, L]`, specialized to `h(t) = e^{-k t}` (`k ≥ 0`). -/
private lemma one_add_Sm_sq_sub_Cm_sq {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    1 ≤ (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 + Sm k t) ^ 2 - Cm k t ^ 2
  have hg0 : g 0 = 1 := by simp [g, Sm, Cm]
  have hmono : MonotoneOn g (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    · exact (((continuous_const.add (continuous_Sm k)).pow 2).sub ((continuous_Cm k).pow 2)).continuousOn
    · exact fun t _ => (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).pow 2 |>.sub
        ((hasDerivAt_Cm k t).pow 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hd : HasDerivAt g
          (2 * Real.exp (-k * t) * ((1 + Sm k t) * Real.sinh t - Cm k t * Real.cosh t)) t := by
        have h1 : HasDerivAt (fun x => (1 + Sm k x) ^ 2)
            ((2 : ℕ) * (1 + Sm k t) ^ (2 - 1) * (0 + Real.exp (-k * t) * Real.sinh t)) t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).pow 2
        have h2 : HasDerivAt (fun x => Cm k x ^ 2)
            ((2 : ℕ) * Cm k t ^ (2 - 1) * (Real.exp (-k * t) * Real.cosh t)) t :=
          (hasDerivAt_Cm k t).pow 2
        exact (h1.sub h2).congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      apply mul_nonneg (by positivity)
      linarith [exp_cosh_sub_integral_le_sinh hk ht0]
  have := hmono ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  linarith [hg0]

private lemma Cm_lt_one_add_Sm {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Cm k L < 1 + Sm k L := by
  have h1 := one_add_Sm_sq_sub_Cm_sq hk hL
  have h2 : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have h3 : 0 ≤ Cm k L := Cm_nonneg k hL
  nlinarith

/-- Define `M(k, L) = (1/2) log ((1 + Sm + Cm) / (1 + Sm - Cm)) = arctanh(Cm / (1 + Sm))`. -/
private noncomputable def Mfun (k L : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L))

private lemma tanh_Mfun {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Real.tanh (Mfun k L) = Cm k L / (1 + Sm k L) := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hCm : 0 ≤ Cm k L := Cm_nonneg k hL
  have hSm : 0 ≤ Sm k L := Sm_nonneg k hL
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hq : 0 < (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := div_pos hnum hden
  have hexp2 : Real.exp (2 * Mfun k L) = (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    simp only [Mfun]
    rw [show (2 : ℝ) * ((1 / 2) * Real.log _) = Real.log _ by ring, Real.exp_log hq]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (Mfun k L) := Real.exp_pos _
  have he2 : Real.exp (Mfun k L) ^ 2 = Real.exp (2 * Mfun k L) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h_inv : Real.exp (-Mfun k L) = (Real.exp (Mfun k L))⁻¹ := Real.exp_neg _
  rw [h_inv]
  have h_eq : ((Real.exp (Mfun k L) - (Real.exp (Mfun k L))⁻¹) / 2) /
      ((Real.exp (Mfun k L) + (Real.exp (Mfun k L))⁻¹) / 2) =
      (Real.exp (2 * Mfun k L) - 1) / (Real.exp (2 * Mfun k L) + 1) := by
    rw [← he2]
    field_simp [hpos.ne', (show Real.exp (Mfun k L) ^ 2 + 1 ≠ 0 by positivity)]
    try ring
  rw [h_eq, hexp2]
  field_simp [hden.ne', (show 1 + Sm k L ≠ 0 by linarith)]
  try ring

private lemma Mfun_nonneg {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : 0 ≤ Mfun k L := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hCm : 0 ≤ Cm k L := Cm_nonneg k hL
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hge1 : 1 ≤ (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    rw [one_le_div hden]; linarith
  exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)

private lemma Mfun_zero (k : ℝ) : Mfun k 0 = 0 := by
  simp [Mfun, Sm, Cm]

private lemma cosh_Mfun_le {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Real.cosh (Mfun k L) ≤ 1 + Sm k L := by
  have h1 := one_add_Sm_sq_sub_Cm_sq hk hL
  have ht := tanh_Mfun hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have hch : Real.cosh (Mfun k L) ^ 2 * (1 - Real.tanh (Mfun k L) ^ 2) = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']
    have := Real.cosh_sq_sub_sinh_sq (Mfun k L); linarith
  rw [ht] at hch
  have hsq : Real.cosh (Mfun k L) ^ 2 ≤ (1 + Sm k L) ^ 2 := by
    have : (1 - (Cm k L / (1 + Sm k L)) ^ 2) = ((1 + Sm k L) ^ 2 - Cm k L ^ 2) / (1 + Sm k L) ^ 2 := by
      field_simp [hSm.ne']
    rw [this] at hch
    have hpos : 0 < (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by linarith
    have h_eq : Real.cosh (Mfun k L) ^ 2 = (1 + Sm k L) ^ 2 / ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
      field_simp [hSm.ne', hpos.ne'] at hch ⊢; linarith
    rw [h_eq, div_le_iff₀ hpos]
    nlinarith
  nlinarith [Real.cosh_pos (Mfun k L)]

private lemma Mfun_le_self {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : Mfun k L ≤ L := by
  have ht := tanh_Mfun hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have h_le : Cm k L / (1 + Sm k L) ≤ Real.tanh L := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ hSm (Real.cosh_pos L)]
    linarith [exp_cosh_sub_integral_le_sinh hk hL]
  rw [← ht] at h_le
  by_contra hlt
  push_neg at hlt
  linarith [strictMono_tanh' hlt]

private lemma k_mul_tanh_Mfun_lt_one {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    k * Real.tanh (Mfun k L) < 1 := by
  rw [tanh_Mfun hk hL]
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  rw [mul_div_assoc', div_lt_one hSm]
  have hode := exp_cosh_eq_Sm_sub_kCm k L
  have hpos : 0 < Real.exp (-k * L) * Real.cosh L := mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  linarith

private lemma two_Mfun_ge_case_01 {k L : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hL : 0 ≤ L) :
    (1 - k) * L ≤ 2 * Mfun k L := by
  have hlt := Cm_lt_one_add_Sm hk0 hL
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith [Sm_nonneg k hL, Cm_nonneg k hL]
  have h_um : Sm k L + Cm k L = ∫ y in (0 : ℝ)..L, Real.exp ((1 - k) * y) := by
    have hsub : ∀ y, Real.exp ((1 - k) * y) =
        Real.exp (-k * y) * Real.sinh y + Real.exp (-k * y) * Real.cosh y := fun y => by
      rw [Real.sinh_eq, Real.cosh_eq]
      have : Real.exp ((1 - k) * y) = Real.exp (-k * y) * Real.exp y := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    simp_rw [hsub]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.sinh y).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.cosh y).intervalIntegrable 0 L)]
    rfl
  have h_exp_le : Real.exp ((1 - k) * L) ≤ 1 + Sm k L + Cm k L := by
    have h_int : Real.exp ((1 - k) * L) - 1 = (1 - k) * ∫ y in (0 : ℝ)..L, Real.exp ((1 - k) * y) := by
      rw [← intervalIntegral.integral_const_mul]
      have hF : ∀ y, HasDerivAt (fun x => Real.exp ((1 - k) * x)) ((1 - k) * Real.exp ((1 - k) * y)) y := fun y => by
        exact (hasDerivAt_exp_mul (1 - k) y).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
        ((by fun_prop : Continuous fun y => (1 - k) * Real.exp ((1 - k) * y)).intervalIntegrable 0 L)]
      simp
    have h_nonneg : 0 ≤ ∫ y in (0 : ℝ)..L, Real.exp ((1 - k) * y) :=
      intervalIntegral.integral_nonneg hL fun y _ => (Real.exp_pos _).le
    rw [add_assoc, h_um]
    nlinarith
  have h_den_le1 : 1 + Sm k L - Cm k L ≤ 1 := by
    have : Cm k L - Sm k L = ∫ y in (0 : ℝ)..L, Real.exp (-(1 + k) * y) := by
      have hsub : ∀ y, Real.exp (-(1 + k) * y) =
          Real.exp (-k * y) * Real.cosh y - Real.exp (-k * y) * Real.sinh y := fun y => by
        rw [Real.sinh_eq, Real.cosh_eq]
        have : Real.exp (-(1 + k) * y) = Real.exp (-k * y) * Real.exp (-y) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      simp_rw [hsub]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.cosh y).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.sinh y).intervalIntegrable 0 L)]
      rfl
    have h_nn : 0 ≤ ∫ y in (0 : ℝ)..L, Real.exp (-(1 + k) * y) :=
      intervalIntegral.integral_nonneg hL fun y _ => (Real.exp_pos _).le
    linarith
  have h_exp2 : Real.exp ((1 - k) * L) ≤ (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    rw [le_div_iff₀ hden]
    nlinarith [Real.exp_pos ((1 - k) * L)]
  have hlog := Real.log_le_log (Real.exp_pos _) h_exp2
  rw [Real.log_exp] at hlog
  simp only [Mfun]; linarith

private lemma hasDerivAt_Mfun {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    HasDerivAt (Mfun k)
      (Real.exp (-k * L) * Real.cosh (Mfun k L) * Real.cosh (L - Mfun k L) / (1 + Sm k L)) L := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith [Cm_nonneg k hL]
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have h1 : HasDerivAt (fun t => 1 + Sm k t + Cm k t)
      (0 + Real.exp (-k * L) * Real.sinh L + Real.exp (-k * L) * Real.cosh L) L :=
    ((hasDerivAt_const L (1 : ℝ)).add (hasDerivAt_Sm k L)).add (hasDerivAt_Cm k L)
  have h2 : HasDerivAt (fun t => 1 + Sm k t - Cm k t)
      (0 + Real.exp (-k * L) * Real.sinh L - Real.exp (-k * L) * Real.cosh L) L :=
    ((hasDerivAt_const L (1 : ℝ)).add (hasDerivAt_Sm k L)).sub (hasDerivAt_Cm k L)
  have hdiv := h1.div h2 hden.ne'
  have hlog := hdiv.log (div_pos hnum hden).ne'
  have hM := hlog.const_mul (1 / 2 : ℝ)
  have h_ch2 : Real.cosh (Mfun k L) ^ 2 = (1 + Sm k L) ^ 2 / ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
    have hch : Real.cosh (Mfun k L) ^ 2 * (1 - Real.tanh (Mfun k L) ^ 2) = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos _).ne']
      have := Real.cosh_sq_sub_sinh_sq (Mfun k L); linarith
    rw [tanh_Mfun hk hL] at hch
    have hpos : 0 < (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by nlinarith
    field_simp [hSm.ne', hpos.ne'] at hch ⊢; linarith
  have h_chsub : Real.cosh (L - Mfun k L) =
      Real.cosh (Mfun k L) * ((1 + Sm k L) * Real.cosh L - Cm k L * Real.sinh L) / (1 + Sm k L) := by
    rw [Real.cosh_sub]
    have hsh : Real.sinh (Mfun k L) = Real.cosh (Mfun k L) * (Cm k L / (1 + Sm k L)) := by
      rw [← tanh_Mfun hk hL, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos _).ne']
    rw [hsh]
    field_simp [hSm.ne']
    try ring
  refine (hM).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [h_chsub]
  have hpos2 : (1 + Sm k L) ^ 2 - Cm k L ^ 2 ≠ 0 := by nlinarith
  have h_rhs : Real.exp (-k * L) * Real.cosh (Mfun k L) *
      (Real.cosh (Mfun k L) * ((1 + Sm k L) * Real.cosh L - Cm k L * Real.sinh L) / (1 + Sm k L)) /
      (1 + Sm k L) =
      Real.exp (-k * L) * ((1 + Sm k L) * Real.cosh L - Cm k L * Real.sinh L) /
        ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
    have : Real.cosh (Mfun k L) * (Real.cosh (Mfun k L) *
        ((1 + Sm k L) * Real.cosh L - Cm k L * Real.sinh L)) =
        Real.cosh (Mfun k L) ^ 2 * ((1 + Sm k L) * Real.cosh L - Cm k L * Real.sinh L) := by ring
    rw [mul_div_assoc', mul_assoc, this, h_ch2]
    field_simp [hSm.ne', hpos2]
  rw [h_rhs]
  field_simp [hnum.ne', hden.ne', hpos2]
  try ring

private noncomputable def Hfun (k L : ℝ) : ℝ :=
  (1 + Sp k (Mfun k L) + Sm k L) * Real.tanh L - Cp k (Mfun k L)

private lemma Hfun_zero (k : ℝ) : Hfun k 0 = 0 := by
  simp [Hfun, Mfun_zero, Sp, Sm, Cp]

private lemma Hfun_nonneg_of_deriv_cond {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hcond : ∀ L ∈ Icc 0 R,
      Real.cosh (L - Mfun k L) ^ 2 ≤
        Real.exp (k * (L - Mfun k L)) * Real.cosh (Mfun k L) / Real.cosh L +
          Real.exp (-k * Mfun k L) * Real.sinh L ^ 2) :
    ∀ L ∈ Icc 0 R, 0 ≤ Hfun k L := by
  have hderiv : ∀ L ∈ Icc 0 R,
      HasDerivAt (Hfun k)
        ((1 + Sp k (Mfun k L) + Sm k L) / Real.cosh L ^ 2 +
          Real.exp (-k * L) * Real.sinh L ^ 2 / Real.cosh L -
          Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) * Real.cosh (L - Mfun k L) ^ 2 /
            ((1 + Sm k L) * Real.cosh L)) L := by
    intro L hL
    have hM := hasDerivAt_Mfun hk hL.1
    have hSp := (hasDerivAt_Sp k (Mfun k L)).comp L hM
    have hCp := (hasDerivAt_Cp k (Mfun k L)).comp L hM
    have htanh := hasDerivAt_tanh' L
    have hsum := ((hasDerivAt_const L (1 : ℝ)).add hSp).add (hasDerivAt_Sm k L)
    have hH := (hsum.mul htanh).sub hCp
    refine (hH).congr_deriv ?_
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [Real.tanh_eq_sinh_div_cosh]
    have h_chsub : Real.cosh (Mfun k L) * Real.cosh L - Real.sinh (Mfun k L) * Real.sinh L =
        Real.cosh (L - Mfun k L) := by
      rw [Real.cosh_sub]; ring
    have h_exp : Real.exp (-k * (L - Mfun k L)) = Real.exp (-k * L) * Real.exp (k * Mfun k L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h_exp]
    have hSm : 1 + Sm k L ≠ 0 := by linarith [Sm_nonneg k hL.1]
    field_simp [(Real.cosh_pos L).ne', hSm]
    rw [← h_chsub]; ring
  have hmono : MonotoneOn (Hfun k) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    · exact fun L hL => (hderiv L hL).continuousAt.continuousWithinAt
    · exact fun L hL => (hderiv L (interior_subset hL)).differentiableAt.differentiableWithinAt
    · intro L hL
      have hLI := interior_subset hL
      rw [(hderiv L hLI).deriv]
      have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hLI.1]
      have hSp : 0 ≤ Sp k (Mfun k L) := Sp_nonneg k (Mfun_nonneg hk hLI.1)
      have hchM : Real.cosh (Mfun k L) ≤ 1 + Sm k L := cosh_Mfun_le hk hLI.1
      have hchL : 0 < Real.cosh L := Real.cosh_pos L
      have hc := hcond L hLI
      have h1 : Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) * Real.cosh (L - Mfun k L) ^ 2 ≤
          Real.cosh (Mfun k L) ^ 2 / Real.cosh L +
            Real.cosh (Mfun k L) * Real.exp (-k * L) * Real.sinh L ^ 2 := by
        have hpos : 0 < Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) := by positivity
        have hm := mul_le_mul_of_nonneg_left hc hpos.le
        have he1 : Real.exp (-k * (L - Mfun k L)) * Real.exp (k * (L - Mfun k L)) = 1 := by
          rw [← Real.exp_add]; simp
        have he2 : Real.exp (-k * (L - Mfun k L)) * Real.exp (-k * Mfun k L) = Real.exp (-k * L) := by
          rw [← Real.exp_add]; ring_nf
        calc Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) * Real.cosh (L - Mfun k L) ^ 2
            ≤ Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) *
              (Real.exp (k * (L - Mfun k L)) * Real.cosh (Mfun k L) / Real.cosh L +
                Real.exp (-k * Mfun k L) * Real.sinh L ^ 2) := hm
          _ = Real.cosh (Mfun k L) ^ 2 / Real.cosh L +
              Real.cosh (Mfun k L) * Real.exp (-k * L) * Real.sinh L ^ 2 := by
            rw [mul_add]
            congr 1
            · rw [mul_div_assoc', mul_comm (Real.exp (-k * (L - Mfun k L))), mul_assoc,
                ← mul_assoc (Real.exp (-k * (L - Mfun k L))), he1, one_mul, ← sq]
            · rw [mul_comm (Real.exp (-k * (L - Mfun k L))), mul_assoc,
                ← mul_assoc (Real.exp (-k * (L - Mfun k L))), he2]; ring
      have h2 : Real.cosh (Mfun k L) ^ 2 / Real.cosh L +
          Real.cosh (Mfun k L) * Real.exp (-k * L) * Real.sinh L ^ 2 ≤
          (1 + Sm k L) ^ 2 / Real.cosh L +
            (1 + Sm k L) * Real.exp (-k * L) * Real.sinh L ^ 2 := by
        have hsq : Real.cosh (Mfun k L) ^ 2 ≤ (1 + Sm k L) ^ 2 :=
          sq_le_sq' (by linarith [Real.cosh_pos (Mfun k L)]) hchM
        have h3 : 0 ≤ Real.exp (-k * L) * Real.sinh L ^ 2 := by positivity
        nlinarith [div_le_div_of_nonneg_right hsq hchL.le, mul_le_mul_of_nonneg_right hchM h3]
      have h3 : Real.exp (-k * (L - Mfun k L)) * Real.cosh (Mfun k L) * Real.cosh (L - Mfun k L) ^ 2 /
          ((1 + Sm k L) * Real.cosh L) ≤
          (1 + Sm k L) / Real.cosh L ^ 2 + Real.exp (-k * L) * Real.sinh L ^ 2 / Real.cosh L := by
        rw [div_le_iff₀ (mul_pos hSm hchL)]
        have h_eq : ((1 + Sm k L) / Real.cosh L ^ 2 +
            Real.exp (-k * L) * Real.sinh L ^ 2 / Real.cosh L) * ((1 + Sm k L) * Real.cosh L) =
            (1 + Sm k L) ^ 2 / Real.cosh L +
              (1 + Sm k L) * Real.exp (-k * L) * Real.sinh L ^ 2 := by
          field_simp [hchL.ne']; try ring
        rw [h_eq]; exact le_trans h1 h2
      have h4 : (1 + Sm k L) / Real.cosh L ^ 2 ≤ (1 + Sp k (Mfun k L) + Sm k L) / Real.cosh L ^ 2 := by
        gcongr; linarith
      linarith
  intro L hL
  have := hmono ⟨le_rfl, hR⟩ hL hL.1
  rwa [Hfun_zero] at this

private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x / (1 - x ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ x ∈ Icc 0 u, HasDerivAt f (-4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hxp1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne').congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]; field_simp [hx1.ne']; try ring
    have hd2 : HasDerivAt (fun y => 2 * y / (1 - y ^ 2)) (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
      refine (((hasDerivAt_id x).const_mul 2).div
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) hx2).congr_deriv ?_
      dsimp only [id_eq]; norm_num; field_simp [hx2]; try ring
    refine ((hd1.log (div_pos hxp1 hx1).ne').sub hd2).congr_deriv ?_
    field_simp [hx1.ne', hxp1.ne', hx2]; try ring
  have hfanti : AntitoneOn f (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have hle := hfanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  linarith [hf0]

private lemma exp_kMk_le_three {k : ℝ} (hk2 : 2 ≤ k) :
    Real.exp (k * ((1 / 2) * Real.log ((k + 1) / (k - 1)))) ≤ 3 := by
  let g : ℝ → ℝ := fun t => t * Real.log ((t + 1) / (t - 1))
  have hg_deriv : ∀ t ∈ Ici (2 : ℝ),
      HasDerivAt g (Real.log ((t + 1) / (t - 1)) - 2 * t / (t ^ 2 - 1)) t := by
    intro t ht
    have ht2 : 2 ≤ t := Set.mem_Ici.mp ht
    have ht1 : 0 < t - 1 := by linarith
    have htp1 : 0 < t + 1 := by linarith
    have h1 : HasDerivAt (fun x => (x + 1) / (x - 1)) (-2 / (t - 1) ^ 2) t := by
      refine (((hasDerivAt_id t).add_const 1).div ((hasDerivAt_id t).sub_const 1) ht1.ne').congr_deriv ?_
      dsimp only [id_eq]; field_simp [ht1.ne']; try ring
    refine ((hasDerivAt_id t).mul (h1.log (div_pos htp1 ht1).ne')).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht1.ne', htp1.ne', (show t ^ 2 - 1 ≠ 0 by nlinarith)]; try ring
  have h_mono : AntitoneOn g (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht2 : 2 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hg_deriv t (interior_subset ht)).deriv]
      have hlog := log_one_add_div_one_sub_le (u := 1 / t) (by positivity)
        (by rw [div_lt_one (by linarith)]; linarith)
      have h_eq1 : (1 + 1 / t) / (1 - 1 / t) = (t + 1) / (t - 1) := by
        field_simp [(show t ≠ 0 by linarith), (show t - 1 ≠ 0 by linarith)]; try ring
      have h_eq2 : 2 * (1 / t) / (1 - (1 / t) ^ 2) = 2 * t / (t ^ 2 - 1) := by
        field_simp [(show t ≠ 0 by linarith), (show t ^ 2 - 1 ≠ 0 by nlinarith)]; try ring
      rw [h_eq1, h_eq2] at hlog
      linarith
  have hle := h_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk2) hk2
  simp only [g] at hle
  have h2val : (2 : ℝ) * Real.log ((2 + 1) / (2 - 1)) = 2 * Real.log 3 := by norm_num
  rw [h2val] at hle
  have hkMk : k * ((1 / 2) * Real.log ((k + 1) / (k - 1))) ≤ Real.log 3 := by linarith
  calc Real.exp (k * ((1 / 2) * Real.log ((k + 1) / (k - 1))))
      ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr hkMk
    _ = 3 := Real.exp_log (by norm_num)

private lemma Hfun_nonneg_case_23_large {k L : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hL : 3 / 2 ≤ L) :
    0 ≤ Hfun k L := by
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hM0 : 0 ≤ Mfun k L := Mfun_nonneg hk0 hL0
  have hMtanh : k * Real.tanh (Mfun k L) < 1 := k_mul_tanh_Mfun_lt_one hk0 hL0
  set M : ℝ := Mfun k L
  have hk1 : 0 < k - 1 := by linarith
  have hkp1 : 0 < k + 1 := by linarith
  set Mk : ℝ := (1 / 2) * Real.log ((k + 1) / (k - 1))
  have hMk_pos : 0 < Mk := mul_pos (by norm_num) (Real.log_pos (by rw [one_lt_div hk1]; linarith))
  have htanh_Mk : Real.tanh Mk = 1 / k := by
    have hq : 0 < (k + 1) / (k - 1) := div_pos hkp1 hk1
    have hexp2 : Real.exp (2 * Mk) = (k + 1) / (k - 1) := by
      simp only [Mk]; rw [show (2 : ℝ) * ((1 / 2) * Real.log _) = Real.log _ by ring, Real.exp_log hq]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp Mk := Real.exp_pos Mk
    have he2 : Real.exp Mk ^ 2 = Real.exp (2 * Mk) := by rw [← Real.exp_nat_mul]; norm_num
    have h_eq : ((Real.exp Mk - (Real.exp Mk)⁻¹) / 2) / ((Real.exp Mk + (Real.exp Mk)⁻¹) / 2) =
        (Real.exp (2 * Mk) - 1) / (Real.exp (2 * Mk) + 1) := by
      rw [← he2]; field_simp [hpos.ne', (show Real.exp Mk ^ 2 + 1 ≠ 0 by positivity)]; try ring
    rw [h_eq, hexp2]; field_simp [hk1.ne', (show k ≠ 0 by linarith)]; try ring
  have hM_le_Mk : M ≤ Mk := by
    by_contra hlt; push_neg at hlt
    have := strictMono_tanh' hlt
    rw [htanh_Mk] at this
    have : 1 < k * Real.tanh M := by
      have := mul_lt_mul_of_pos_left this (show 0 < k by linarith)
      field_simp [(show k ≠ 0 by linarith)] at this; linarith
    linarith
  have htanh_L : 9 / 10 ≤ Real.tanh L := by
    refine le_trans ?_ (strictMono_tanh'.monotone hL)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    have he3 : (19 : ℝ) ≤ Real.exp (3 : ℝ) := by
      have h1 : (2.7182818 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have : (2.7182818 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      linarith
    have he2 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp (3 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have h_eq : ((Real.exp (3 / 2 : ℝ) - (Real.exp (3 / 2 : ℝ))⁻¹) / 2) /
        ((Real.exp (3 / 2 : ℝ) + (Real.exp (3 / 2 : ℝ))⁻¹) / 2) =
        (Real.exp 3 - 1) / (Real.exp 3 + 1) := by
      rw [← he2]; field_simp [hpos.ne', (show Real.exp (3 / 2 : ℝ) ^ 2 + 1 ≠ 0 by positivity)]; try ring
    rw [h_eq, le_div_iff₀ (by positivity)]
    linarith
  have hdec : (1 + Sp k Mk) * (9 / 10) - Cp k Mk ≤ (1 + Sp k M) * (9 / 10) - Cp k M := by
    let g : ℝ → ℝ := fun x => (1 + Sp k x) * (9 / 10) - Cp k x
    have hanti : AntitoneOn g (Icc M Mk) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc M Mk)
      · exact (((continuous_const.add (continuous_Sp k)).mul continuous_const).sub (continuous_Cp k)).continuousOn
      · exact fun x _ => ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_Sp k x)).mul_const (9 / 10)).sub
          (hasDerivAt_Cp k x)).differentiableAt.differentiableWithinAt
      · intro x _
        have hd : HasDerivAt g (Real.exp (k * x) * (Real.sinh x * (9 / 10) - Real.cosh x)) x :=
          ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_Sp k x)).mul_const (9 / 10)).sub
            (hasDerivAt_Cp k x)).congr_deriv (by ring)
        rw [hd.deriv]
        have hlt : Real.sinh x < Real.cosh x := Real.sinh_lt_cosh x
        have hch : 0 < Real.cosh x := Real.cosh_pos x
        have he : 0 < Real.exp (k * x) := Real.exp_pos _
        nlinarith
    exact hanti ⟨le_rfl, hM_le_Mk⟩ ⟨hM_le_Mk, le_rfl⟩ hM_le_Mk
  have h1 := exp_cosh_eq_Sp_add_kCp k Mk
  have h2 := exp_sinh_eq_Cp_add_kSp k Mk
  have h_sh_ch : Real.sinh Mk = Real.cosh Mk / k := by
    have ht := htanh_Mk
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos Mk).ne'] at ht
    rw [ht]; ring
  have hSp_Mk : Sp k Mk = 1 / (k ^ 2 - 1) := by
    have hk21 : k ^ 2 - 1 ≠ 0 := by nlinarith
    have h_rel : k * (Cp k Mk + k * Sp k Mk) = 1 + Sp k Mk + k * Cp k Mk := by
      rw [← h2, ← h1, h_sh_ch]; field_simp [(show k ≠ 0 by linarith)]; try ring
    field_simp [hk21]; linarith
  have hch_Mk : Real.cosh Mk = k / Real.sqrt (k ^ 2 - 1) := by
    have hsq : Real.cosh Mk ^ 2 * (1 - (1 / k) ^ 2) = 1 := by
      have : Real.cosh Mk ^ 2 * (1 - Real.tanh Mk ^ 2) = 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos Mk).ne']
        have := Real.cosh_sq_sub_sinh_sq Mk; linarith
      rwa [htanh_Mk] at this
    have hk21 : 0 < k ^ 2 - 1 := by nlinarith
    have h_eq : Real.cosh Mk ^ 2 = (k / Real.sqrt (k ^ 2 - 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hk21.le]
      field_simp [(show k ≠ 0 by linarith), hk21.ne'] at hsq ⊢; linarith
    have hpos : 0 < k / Real.sqrt (k ^ 2 - 1) := div_pos (by linarith) (Real.sqrt_pos.mpr hk21)
    nlinarith [Real.cosh_pos Mk]
  have hsh_Mk : Real.sinh Mk = 1 / Real.sqrt (k ^ 2 - 1) := by
    rw [h_sh_ch, hch_Mk]; field_simp [(show k ≠ 0 by linarith)]; try ring
  have hCp_Mk : Cp k Mk = Real.exp (k * Mk) / Real.sqrt (k ^ 2 - 1) - k / (k ^ 2 - 1) := by
    rw [hSp_Mk, hsh_Mk, mul_one_div, mul_one_div] at h2; linarith
  have hexp_kMk : Real.exp (k * Mk) ≤ 3 := exp_kMk_le_three hk2
  have hMk_pos_val : 0 ≤ (1 + Sp k Mk) * (9 / 10) - Cp k Mk := by
    rw [hSp_Mk, hCp_Mk]
    have hk21 : 0 < k ^ 2 - 1 := by nlinarith
    have hsq : 0 < Real.sqrt (k ^ 2 - 1) := Real.sqrt_pos.mpr hk21
    have h_ub : Real.exp (k * Mk) / Real.sqrt (k ^ 2 - 1) ≤ 3 / Real.sqrt (k ^ 2 - 1) :=
      div_le_div_of_nonneg_right hexp_kMk hsq.le
    have h_sq_ineq : 30 * Real.sqrt (k ^ 2 - 1) ≤ 9 * k ^ 2 + 10 * k := by
      have h1 : (30 * Real.sqrt (k ^ 2 - 1)) ^ 2 ≤ (9 * k ^ 2 + 10 * k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk21.le]
        have : (9 * k ^ 2 + 10 * k) ^ 2 - 30 ^ 2 * (k ^ 2 - 1) =
            81 * (k - 2) ^ 4 + 828 * (k - 2) ^ 3 + 2224 * (k - 2) ^ 2 + 1552 * (k - 2) + 436 := by ring
        nlinarith [sq_nonneg (k - 2), pow_nonneg (sub_nonneg.mpr hk2) 3, pow_nonneg (sub_nonneg.mpr hk2) 4]
      nlinarith
    have h_div : 3 / Real.sqrt (k ^ 2 - 1) ≤ (1 + 1 / (k ^ 2 - 1)) * (9 / 10) + k / (k ^ 2 - 1) := by
      have h_rhs : (1 + 1 / (k ^ 2 - 1)) * (9 / 10) + k / (k ^ 2 - 1) =
          (9 * k ^ 2 + 10 * k) / (10 * (k ^ 2 - 1)) := by field_simp [hk21.ne']; try ring
      rw [h_rhs, div_le_div_iff₀ hsq (by positivity)]
      have : 3 * (10 * (k ^ 2 - 1)) = 30 * Real.sqrt (k ^ 2 - 1) * Real.sqrt (k ^ 2 - 1) := by
        rw [mul_assoc, Real.mul_self_sqrt hk21.le]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h_sq_ineq hsq.le
    linarith
  have hSm : 0 ≤ Sm k L := Sm_nonneg k hL0
  have hSp : 0 ≤ Sp k M := Sp_nonneg k hM0
  have h1 : (1 + Sp k M) * (9 / 10) ≤ (1 + Sp k M + Sm k L) * Real.tanh L := by
    calc (1 + Sp k M) * (9 / 10) ≤ (1 + Sp k M + Sm k L) * (9 / 10) := by nlinarith
      _ ≤ (1 + Sp k M + Sm k L) * Real.tanh L := by gcongr
  simp only [Hfun, M]
  linarith

private lemma Hfun_nonneg {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : 0 ≤ Hfun k L := by
  by_cases hk1 : k ≤ 1
  · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
      test1_case_01 hk hk1 (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1))
        (by linarith [two_Mfun_ge_case_01 hk hk1 ht.1]) |> fun h => by
          simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
  · push_neg at hk1
    by_cases hk2 : k ≤ 2
    · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
        test1_case_12 hk1.le hk2 (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1)) |> fun h => by
          simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
    · push_neg at hk2
      by_cases hk3 : k ≤ 3
      · by_cases hL15 : L ≤ 3 / 2
        · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
            test1_case_23_small hk2.le hk3 (Mfun_nonneg hk ht.1)
              (sub_nonneg.mpr (Mfun_le_self hk ht.1))
              (by linarith [ht.2, Mfun_nonneg hk ht.1])
              (k_mul_tanh_Mfun_lt_one hk ht.1).le |> fun h => by
                simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
        · push_neg at hL15
          exact Hfun_nonneg_case_23_large hk2.le hk3 hL15.le
      · push_neg at hk3
        exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
          test1_case_ge3 hk3.le (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1)) |> fun h => by
            simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩

/-- The key 3-variable inequality `F(k, L1, L2) ≥ 0` via compact-box minimization! -/
private noncomputable def Fbox (k L1 L2 : ℝ) : ℝ :=
  (Sp k L2 + Sm k L1) ^ 2 + 2 * (Sp k L2 + Sm k L1) - 2 * Cp k L2 * Cm k L1

private lemma hasDerivAt_Fbox_right (k a b : ℝ) :
    HasDerivAt (fun y => Fbox k a y)
      (2 * Real.exp (k * b) * Real.cosh b * ((1 + Sp k b + Sm k a) * Real.tanh b - Cm k a)) b := by
  unfold Fbox
  have h1 := (((hasDerivAt_Sp k b).add_const (Sm k a)).pow 2).add
    (((hasDerivAt_Sp k b).add_const (Sm k a)).const_mul 2)
  have h2 := ((hasDerivAt_Cp k b).const_mul 2).mul_const (Cm k a)
  refine (h1.sub h2).congr_deriv ?_
  norm_num
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos b).ne']
  try ring

private lemma hasDerivAt_Fbox_left (k a b : ℝ) :
    HasDerivAt (fun x => Fbox k x b)
      (2 * Real.exp (-k * a) * Real.cosh a * ((1 + Sp k b + Sm k a) * Real.tanh a - Cp k b)) a := by
  unfold Fbox
  have h1 := (((hasDerivAt_Sm k a).const_add (Sp k b)).pow 2).add
    (((hasDerivAt_Sm k a).const_add (Sp k b)).const_mul 2)
  have h2 := (hasDerivAt_Cm k a).const_mul (2 * Cp k b)
  refine (h1.sub h2).congr_deriv ?_
  norm_num
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne']
  try ring

private lemma left_deriv_nonpos_of_isMinOn {f : ℝ → ℝ} {a b d : ℝ}
    (hb : a < b) (hd : HasDerivAt f d b) (hmin : ∀ x ∈ Icc a b, f b ≤ f x) : d ≤ 0 := by
  by_contra hpos; push Not at hpos
  have h_ev := hd.tendsto_slope_zero_left
  have h_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), f (b + t) < f b := by
    filter_upwards [h_ev.eventually (lt_mem_nhds hpos), Ioo_mem_nhdsLT (sub_neg.mpr hb)] with t ht1 ht2
    have ht_neg : t < 0 := ht2.2
    rw [smul_eq_mul] at ht1
    have hmul := mul_lt_mul_of_neg_left ht1 ht_neg
    rw [← mul_assoc, mul_inv_cancel₀ ht_neg.ne, one_mul, mul_zero] at hmul
    linarith
  obtain ⟨t, ht1, ht2⟩ := (h_neg.and (Ioo_mem_nhdsLT (sub_neg.mpr hb))).exists
  have hmem : b + t ∈ Icc a b := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
  exact absurd (hmin (b + t) hmem) (not_le.mpr ht1)

private lemma Fbox_b_lt_M {k a b : ℝ} (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hb_pos : 0 < b)
    (hB_le : (1 + Sp k b + Sm k a) * Real.tanh b - Cm k a ≤ 0) : b < Mfun k a := by
  have hSp_pos : 0 < Sp k b := intervalIntegral.integral_pos hb_pos
    (by fun_prop : Continuous fun x => Real.exp (k * x) * Real.sinh x).continuousOn
    (fun x hx => mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hx.1.le))
    ⟨b, ⟨hb_pos.le, le_rfl⟩, mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hb_pos)⟩
  have htb_pos : 0 < Real.tanh b := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hb_pos) (Real.cosh_pos b)
  have h_lt : (1 + Sm k a) * Real.tanh b < Cm k a := by
    have h1 : (1 + Sm k a) * Real.tanh b < (1 + Sp k b + Sm k a) * Real.tanh b := by
      nlinarith only [hSp_pos, htb_pos]
    linarith only [h1, hB_le]
  have h_lt2 : Real.tanh b < Real.tanh (Mfun k a) := by
    rw [tanh_Mfun hk ha0, lt_div_iff₀ (by linarith [Sm_nonneg k ha0])]
    linarith only [h_lt]
  by_contra hge; push Not at hge
  linarith only [h_lt2, strictMono_tanh'.monotone hge]

private lemma Fbox_H_pos {k a b : ℝ} (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hb_lt_M : b < Mfun k a) :
    0 < (1 + Sp k b + Sm k a) * Real.tanh a - Cp k b := by
  let g : ℝ → ℝ := fun y => (1 + Sp k y + Sm k a) * Real.tanh a - Cp k y
  have hstrict : StrictAntiOn g (Icc b (Mfun k a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b (Mfun k a))
    · have hSp_c := continuous_Sp k
      have hCp_c := continuous_Cp k
      exact ((((continuous_const (y := (1 : ℝ))).add hSp_c).add (continuous_const (y := Sm k a))).mul_const
        (Real.tanh a)).sub hCp_c |>.continuousOn
    · intro y _
      have hd : HasDerivAt g (Real.exp (k * y) * (Real.sinh y * Real.tanh a - Real.cosh y)) y :=
        (((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_Sp k y)).add_const (Sm k a)).mul_const
          (Real.tanh a)).sub (hasDerivAt_Cp k y)).congr_deriv (by ring)
      rw [hd.deriv]
      have ht1 : Real.tanh a < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos a)]; exact Real.sinh_lt_cosh a
      have hsh_lt : Real.sinh y < Real.cosh y := Real.sinh_lt_cosh y
      have hsh_abs : |Real.sinh y| < Real.cosh y := by
        rw [abs_lt]; constructor
        · have := Real.sinh_lt_cosh (-y); rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
        · exact hsh_lt
      have ht_nn : 0 ≤ Real.tanh a := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr ha0) (Real.cosh_pos a).le
      have hneg : Real.sinh y * Real.tanh a < Real.cosh y := by
        calc Real.sinh y * Real.tanh a ≤ |Real.sinh y| * Real.tanh a := by
              gcongr; exact le_abs_self _
          _ ≤ |Real.sinh y| * 1 := by gcongr
          _ < Real.cosh y := by linarith
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hneg)
  have hgt : g (Mfun k a) < g b := hstrict ⟨le_rfl, hb_lt_M.le⟩ ⟨hb_lt_M.le, le_rfl⟩ hb_lt_M
  have hge0 : 0 ≤ g (Mfun k a) := Hfun_nonneg hk ha0
  linarith only [hgt, hge0]

private lemma continuous_Fbox (k : ℝ) : Continuous (fun p : ℝ × ℝ => Fbox k p.1 p.2) := by
  unfold Fbox
  have hSp : Continuous (fun p : ℝ × ℝ => Sp k p.2) := (continuous_Sp k).comp continuous_snd
  have hSm : Continuous (fun p : ℝ × ℝ => Sm k p.1) := (continuous_Sm k).comp continuous_fst
  have hCp : Continuous (fun p : ℝ × ℝ => Cp k p.2) := (continuous_Cp k).comp continuous_snd
  have hCm : Continuous (fun p : ℝ × ℝ => Cm k p.1) := (continuous_Cm k).comp continuous_fst
  exact (((hSp.add hSm).pow 2).add (continuous_const.mul (hSp.add hSm))).sub ((continuous_const.mul hCp).mul hCm)

private lemma nonneg_of_box_min {F : ℝ → ℝ → ℝ} {L1 L2 : ℝ} (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (h0x : ∀ b, 0 ≤ b → 0 ≤ F 0 b)
    (hx0 : ∀ a, 0 ≤ a → 0 ≤ F a 0)
    (hno_int : ∀ a b, 0 < a → 0 < b →
      (∀ y ∈ Icc 0 b, F a b ≤ F a y) →
      (∀ x ∈ Icc 0 a, F a b ≤ F x b) → False) :
    0 ≤ F L1 L2 := by
  set R : ℝ := max L1 L2 + 1
  have hR : 0 < R := lt_of_le_of_lt (le_trans hL1 (le_max_left _ _)) (lt_add_one _)
  have hL1R : L1 ≤ R := le_trans (le_max_left _ _) (le_of_lt (lt_add_one _))
  have hL2R : L2 ≤ R := le_trans (le_max_right _ _) (le_of_lt (lt_add_one _))
  have hcomp : IsCompact (Icc 0 R ×ˢ Icc 0 R) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 R ×ˢ Icc 0 R).Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hR.le⟩, ⟨le_rfl, hR.le⟩⟩⟩
  obtain ⟨⟨a, b⟩, ⟨⟨ha0, haR⟩, ⟨hb0, hbR⟩⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hmin' : ∀ x y, x ∈ Icc 0 R → y ∈ Icc 0 R → F a b ≤ F x y :=
    fun x y hx hy => isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
  suffices h0 : 0 ≤ F a b from le_trans h0 (hmin' L1 L2 ⟨hL1, hL1R⟩ ⟨hL2, hL2R⟩)
  by_cases ha : a = 0
  · subst ha; exact h0x b hb0
  by_cases hb : b = 0
  · subst hb; exact hx0 a ha0
  exact False.elim (hno_int a b (lt_of_le_of_ne ha0 (Ne.symm ha)) (lt_of_le_of_ne hb0 (Ne.symm hb))
    (fun y hy => hmin' a y ⟨ha0, haR⟩ ⟨hy.1, le_trans hy.2 hbR⟩)
    (fun x hx => hmin' x b ⟨hx.1, le_trans hx.2 haR⟩ ⟨hb0, hbR⟩))

private lemma Fbox_nonneg {k L1 L2 : ℝ} (hk : 0 ≤ k) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) :
    0 ≤ Fbox k L1 L2 := by
  refine nonneg_of_box_min hL1 hL2 (continuous_Fbox k) ?_ ?_ ?_
  · intro b hb0
    simp only [Fbox, Sm, Cm, intervalIntegral.integral_same, add_zero, mul_zero, sub_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Sp_nonneg k hb0))
  · intro a ha0
    simp only [Fbox, Sp, Cp, intervalIntegral.integral_same, zero_add, mul_zero, zero_mul, sub_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Sm_nonneg k ha0))
  · intro a b ha_pos hb_pos hmin_y hmin_x
    have hd2_le := left_deriv_nonpos_of_isMinOn hb_pos (hasDerivAt_Fbox_right k a b) hmin_y
    have hB_le : (1 + Sp k b + Sm k a) * Real.tanh b - Cm k a ≤ 0 :=
      nonpos_of_mul_nonpos_right hd2_le (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.cosh_pos _))
    have hb_lt_M : b < Mfun k a := Fbox_b_lt_M hk ha_pos.le hb_pos hB_le
    have hH_pos : 0 < (1 + Sp k b + Sm k a) * Real.tanh a - Cp k b := Fbox_H_pos hk ha_pos.le hb_lt_M
    have hd1_le := left_deriv_nonpos_of_isMinOn ha_pos (hasDerivAt_Fbox_left k a b) hmin_x
    have hd1_pos : 0 < 2 * Real.exp (-k * a) * Real.cosh a * ((1 + Sp k b + Sm k a) * Real.tanh a - Cp k b) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.cosh_pos _)) hH_pos
    exact absurd hd1_pos (not_lt.mpr hd1_le)

/-! ### Section 3: Universal inequality for `0 ≤ f(x) ≤ f(0) exp(k x)` on `[a, b]` -/

private lemma universal_quad_ineq_k_nonneg {k a b : ℝ} {g h : ℝ → ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hh_cont : ContinuousOn h (Icc 0 a))
    (hg_nn : ∀ x ∈ Icc 0 b, 0 ≤ g x) (hg_ub : ∀ x ∈ Icc 0 b, g x ≤ Real.exp (k * x))
    (hh_nn : ∀ y ∈ Icc 0 a, 0 ≤ h y) (hh_ub : ∀ y ∈ Icc 0 a, h y ≤ Real.exp (-k * y)) :
    let Cp_g := ∫ x in (0 : ℝ)..b, g x * Real.cosh x
    let Sp_g := ∫ x in (0 : ℝ)..b, g x * Real.sinh x
    let Cm_h := ∫ y in (0 : ℝ)..a, h y * Real.cosh y
    let Sm_h := ∫ y in (0 : ℝ)..a, h y * Real.sinh y
    0 ≤ (Sp_g + Sm_h) ^ 2 + 2 * (Sp_g + Sm_h) - 2 * Cp_g * Cm_h := by
  intro Cp_g Sp_g Cm_h Sm_h
  -- Express via u = C + S, v = C - S
  set up : ℝ := ∫ x in (0 : ℝ)..b, g x * Real.exp x
  set vp : ℝ := ∫ x in (0 : ℝ)..b, g x * Real.exp (-x)
  set um : ℝ := ∫ y in (0 : ℝ)..a, h y * Real.exp y
  set vm : ℝ := ∫ y in (0 : ℝ)..a, h y * Real.exp (-y)
  have hg_int_e : IntervalIntegrable (fun x => g x * Real.exp x) volume 0 b :=
    (hg_cont.mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc hb
  have hg_int_ne : IntervalIntegrable (fun x => g x * Real.exp (-x)) volume 0 b :=
    (hg_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable_of_Icc hb
  have hh_int_e : IntervalIntegrable (fun y => h y * Real.exp y) volume 0 a :=
    (hh_cont.mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc ha
  have hh_int_ne : IntervalIntegrable (fun y => h y * Real.exp (-y)) volume 0 a :=
    (hh_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable_of_Icc ha
  have hCp_eq : Cp_g = (up + vp) / 2 := by
    simp only [Cp_g, up, vp, Real.cosh_eq]
    rw [← intervalIntegral.integral_add hg_int_e hg_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hSp_eq : Sp_g = (up - vp) / 2 := by
    simp only [Sp_g, up, vp, Real.sinh_eq]
    rw [← intervalIntegral.integral_sub hg_int_e hg_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hCm_eq : Cm_h = (um + vm) / 2 := by
    simp only [Cm_h, um, vm, Real.cosh_eq]
    rw [← intervalIntegral.integral_add hh_int_e hh_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hSm_eq : Sm_h = (um - vm) / 2 := by
    simp only [Sm_h, um, vm, Real.sinh_eq]
    rw [← intervalIntegral.integral_sub hh_int_e hh_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  -- Step 1: Find L2 ∈ [0, b] with ∫_0^{L2} e^{(k-1)x} dx = vp, and show up ≥ ∫_0^{L2} e^{(k+1)x} dx!
  let Φp : ℝ → ℝ := fun L => ∫ x in (0 : ℝ)..L, Real.exp (k * x) * Real.exp (-x)
  have hΦp_cont : ContinuousOn Φp (Icc 0 b) :=
    (continuous_iff_continuousAt.mpr fun L =>
      (intervalIntegral.integral_hasDerivAt_right
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 L)
        (Continuous.stronglyMeasurableAtFilter
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_exp.comp continuous_neg)) _ _)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp continuous_neg)).continuousAt).continuousAt).continuousOn
  have hvp_nn : 0 ≤ vp := intervalIntegral.integral_nonneg hb fun x hx =>
    mul_nonneg (hg_nn x hx) (Real.exp_pos _).le
  have hvp_ub : vp ≤ Φp b := intervalIntegral.integral_mono_on hb hg_int_ne
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 b)
    fun x hx => mul_le_mul_of_nonneg_right (hg_ub x hx) (Real.exp_pos _).le
  have hΦp0 : Φp 0 = 0 := intervalIntegral.integral_same
  obtain ⟨L2, ⟨hL2_0, hL2_b⟩, hL2_eq⟩ := intermediate_value_Icc hb hΦp_cont ⟨by linarith, hvp_ub⟩
  set up0 : ℝ := ∫ x in (0 : ℝ)..L2, Real.exp (k * x) * Real.exp x
  have hup_ge : up0 ≤ up := by
    -- up - up0 = ∫_0^b (g(x) - 1_{[0,L2]} e^{kx}) (e^x - e^{2 L2} e^{-x}) dx ≥ 0!
    have h1 : vp = ∫ x in (0 : ℝ)..L2, Real.exp (k * x) * Real.exp (-x) := hL2_eq.symm
    have heq : up - up0 =
        (∫ x in (0 : ℝ)..L2, (Real.exp (k * x) - g x) * (Real.exp (2 * L2) * Real.exp (-x) - Real.exp x)) +
        (∫ x in L2..b, g x * (Real.exp x - Real.exp (2 * L2) * Real.exp (-x))) := by
      have hg_e1 : IntervalIntegrable (fun x => g x * Real.exp x) volume 0 L2 :=
        hg_int_e.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_e2 : IntervalIntegrable (fun x => g x * Real.exp x) volume L2 b :=
        hg_int_e.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_ne1 : IntervalIntegrable (fun x => g x * Real.exp (-x)) volume 0 L2 :=
        hg_int_ne.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_ne2 : IntervalIntegrable (fun x => g x * Real.exp (-x)) volume L2 b :=
        hg_int_ne.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have he_e1 : IntervalIntegrable (fun x => Real.exp (k * x) * Real.exp x) volume 0 L2 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp).intervalIntegrable 0 L2
      have he_ne1 : IntervalIntegrable (fun x => Real.exp (k * x) * Real.exp (-x)) volume 0 L2 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 L2
      have hvp_split : vp = (∫ x in (0 : ℝ)..L2, g x * Real.exp (-x)) +
          ∫ x in L2..b, g x * Real.exp (-x) := (intervalIntegral.integral_add_adjacent_intervals hg_ne1 hg_ne2).symm
      have hup_split : up = (∫ x in (0 : ℝ)..L2, g x * Real.exp x) +
          ∫ x in L2..b, g x * Real.exp x := (intervalIntegral.integral_add_adjacent_intervals hg_e1 hg_e2).symm
      have h_i1 : ∫ x in (0 : ℝ)..L2, (Real.exp (k * x) - g x) * (Real.exp (2 * L2) * Real.exp (-x) - Real.exp x) =
          Real.exp (2 * L2) * (Φp L2 - ∫ x in (0 : ℝ)..L2, g x * Real.exp (-x)) -
          (up0 - ∫ x in (0 : ℝ)..L2, g x * Real.exp x) := by
        have hpt : ∀ x, (Real.exp (k * x) - g x) * (Real.exp (2 * L2) * Real.exp (-x) - Real.exp x) =
            (Real.exp (2 * L2) * (Real.exp (k * x) * Real.exp (-x)) -
              Real.exp (2 * L2) * (g x * Real.exp (-x))) -
            (Real.exp (k * x) * Real.exp x - g x * Real.exp x) := fun x => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub
          ((he_ne1.const_mul _).sub (hg_ne1.const_mul _)) (he_e1.sub hg_e1),
          intervalIntegral.integral_sub (he_ne1.const_mul _) (hg_ne1.const_mul _),
          intervalIntegral.integral_sub he_e1 hg_e1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp [Φp, up0]; ring
      have h_i2 : ∫ x in L2..b, g x * (Real.exp x - Real.exp (2 * L2) * Real.exp (-x)) =
          (∫ x in L2..b, g x * Real.exp x) -
          Real.exp (2 * L2) * ∫ x in L2..b, g x * Real.exp (-x) := by
        have hpt : ∀ x, g x * (Real.exp x - Real.exp (2 * L2) * Real.exp (-x)) =
            g x * Real.exp x - Real.exp (2 * L2) * (g x * Real.exp (-x)) := fun x => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hg_e2 (hg_ne2.const_mul _), intervalIntegral.integral_const_mul]
      rw [h_i1, h_i2, hL2_eq, hvp_split, hup_split]
      ring
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..L2, (Real.exp (k * x) - g x) * (Real.exp (2 * L2) * Real.exp (-x) - Real.exp x) :=
      intervalIntegral.integral_nonneg hL2_0 fun x hx => by
        apply mul_nonneg (sub_nonneg.mpr (hg_ub x ⟨hx.1, le_trans hx.2 hL2_b⟩))
        rw [sub_nonneg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hx.2])
    have hnn2 : 0 ≤ ∫ x in L2..b, g x * (Real.exp x - Real.exp (2 * L2) * Real.exp (-x)) :=
      intervalIntegral.integral_nonneg hL2_b fun x hx => by
        apply mul_nonneg (hg_nn x ⟨le_trans hL2_0 hx.1, hx.2⟩)
        rw [sub_nonneg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hx.1])
    linarith
  -- Step 2: Find L1 ∈ [0, a] with ∫_0^{L1} e^{(-k+1)y} dy = um, and show vm ≤ ∫_0^{L1} e^{(-k-1)y} dy!
  let Ψm : ℝ → ℝ := fun L => ∫ y in (0 : ℝ)..L, Real.exp (-k * y) * Real.exp y
  have hΨm_cont : ContinuousOn Ψm (Icc 0 a) :=
    (continuous_iff_continuousAt.mpr fun L =>
      (intervalIntegral.integral_hasDerivAt_right
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp).intervalIntegrable 0 L)
        (Continuous.stronglyMeasurableAtFilter
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp) _ _)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp).continuousAt).continuousAt).continuousOn
  have hum_nn : 0 ≤ um := intervalIntegral.integral_nonneg ha fun y hy =>
    mul_nonneg (hh_nn y hy) (Real.exp_pos _).le
  have hum_ub : um ≤ Ψm a := intervalIntegral.integral_mono_on ha hh_int_e
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp).intervalIntegrable 0 a)
    fun y hy => mul_le_mul_of_nonneg_right (hh_ub y hy) (Real.exp_pos _).le
  have hΨm0 : Ψm 0 = 0 := intervalIntegral.integral_same
  obtain ⟨L1, ⟨hL1_0, hL1_a⟩, hL1_eq⟩ := intermediate_value_Icc ha hΨm_cont ⟨by linarith, hum_ub⟩
  set vm0 : ℝ := ∫ y in (0 : ℝ)..L1, Real.exp (-k * y) * Real.exp (-y)
  have hvm_le : vm ≤ vm0 := by
    have heq : vm0 - vm =
        (∫ y in (0 : ℝ)..L1, (Real.exp (-k * y) - h y) * (Real.exp (-y) - Real.exp (-2 * L1) * Real.exp y)) +
        (∫ y in L1..a, h y * (Real.exp (-2 * L1) * Real.exp y - Real.exp (-y))) := by
      have hh_e1 : IntervalIntegrable (fun y => h y * Real.exp y) volume 0 L1 :=
        hh_int_e.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_e2 : IntervalIntegrable (fun y => h y * Real.exp y) volume L1 a :=
        hh_int_e.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_ne1 : IntervalIntegrable (fun y => h y * Real.exp (-y)) volume 0 L1 :=
        hh_int_ne.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_ne2 : IntervalIntegrable (fun y => h y * Real.exp (-y)) volume L1 a :=
        hh_int_ne.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have he_e1 : IntervalIntegrable (fun y => Real.exp (-k * y) * Real.exp y) volume 0 L1 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul Real.continuous_exp).intervalIntegrable 0 L1
      have he_ne1 : IntervalIntegrable (fun y => Real.exp (-k * y) * Real.exp (-y)) volume 0 L1 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 L1
      have hum_split : um = (∫ y in (0 : ℝ)..L1, h y * Real.exp y) +
          ∫ y in L1..a, h y * Real.exp y := (intervalIntegral.integral_add_adjacent_intervals hh_e1 hh_e2).symm
      have hvm_split : vm = (∫ y in (0 : ℝ)..L1, h y * Real.exp (-y)) +
          ∫ y in L1..a, h y * Real.exp (-y) := (intervalIntegral.integral_add_adjacent_intervals hh_ne1 hh_ne2).symm
      have h_i1 : ∫ y in (0 : ℝ)..L1, (Real.exp (-k * y) - h y) * (Real.exp (-y) - Real.exp (-2 * L1) * Real.exp y) =
          (vm0 - ∫ y in (0 : ℝ)..L1, h y * Real.exp (-y)) -
          Real.exp (-2 * L1) * (Ψm L1 - ∫ y in (0 : ℝ)..L1, h y * Real.exp y) := by
        have hpt : ∀ y, (Real.exp (-k * y) - h y) * (Real.exp (-y) - Real.exp (-2 * L1) * Real.exp y) =
            (Real.exp (-k * y) * Real.exp (-y) - h y * Real.exp (-y)) -
            (Real.exp (-2 * L1) * (Real.exp (-k * y) * Real.exp y) -
              Real.exp (-2 * L1) * (h y * Real.exp y)) := fun y => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub (he_ne1.sub hh_ne1)
          ((he_e1.const_mul _).sub (hh_e1.const_mul _)),
          intervalIntegral.integral_sub he_ne1 hh_ne1,
          intervalIntegral.integral_sub (he_e1.const_mul _) (hh_e1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp [Ψm, vm0]; ring
      have h_i2 : ∫ y in L1..a, h y * (Real.exp (-2 * L1) * Real.exp y - Real.exp (-y)) =
          Real.exp (-2 * L1) * (∫ y in L1..a, h y * Real.exp y) -
          ∫ y in L1..a, h y * Real.exp (-y) := by
        have hpt : ∀ y, h y * (Real.exp (-2 * L1) * Real.exp y - Real.exp (-y)) =
            Real.exp (-2 * L1) * (h y * Real.exp y) - h y * Real.exp (-y) := fun y => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub (hh_e2.const_mul _) hh_ne2, intervalIntegral.integral_const_mul]
      rw [h_i1, h_i2, hL1_eq, hum_split, hvm_split]
      ring
    have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..L1, (Real.exp (-k * y) - h y) * (Real.exp (-y) - Real.exp (-2 * L1) * Real.exp y) :=
      intervalIntegral.integral_nonneg hL1_0 fun y hy => by
        apply mul_nonneg (sub_nonneg.mpr (hh_ub y ⟨hy.1, le_trans hy.2 hL1_a⟩))
        rw [sub_nonneg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hy.2])
    have hnn2 : 0 ≤ ∫ y in L1..a, h y * (Real.exp (-2 * L1) * Real.exp y - Real.exp (-y)) :=
      intervalIntegral.integral_nonneg hL1_a fun y hy => by
        apply mul_nonneg (hh_nn y ⟨le_trans hL1_0 hy.1, hy.2⟩)
        rw [sub_nonneg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hy.1])
    linarith
  -- Step 3: Check vm0 ≤ 1 and monotonicity of F in up and vm!
  have hvm0_le1 : vm0 ≤ 1 := by
    calc vm0 ≤ ∫ y in (0 : ℝ)..L1, Real.exp (-y) := by
          apply intervalIntegral.integral_mono_on hL1_0
            ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.exp (-y)).intervalIntegrable 0 L1)
            ((by fun_prop : Continuous fun y => Real.exp (-y)).intervalIntegrable 0 L1)
          intro y hy
          have he : Real.exp (-k * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
          nlinarith [Real.exp_pos (-y)]
      _ = 1 - Real.exp (-L1) := by
          have hF : ∀ y, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-y)) y := fun y =>
            (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
            ((by fun_prop : Continuous fun y => Real.exp (-y)).intervalIntegrable 0 L1)]
          simp; ring
      _ ≤ 1 := by linarith [Real.exp_pos (-L1)]
  -- Connect (up0, vp) to (Cp k L2, Sp k L2) and (um, vm0) to (Cm k L1, Sm k L1)
  have hCp0 : Cp k L2 = (up0 + vp) / 2 := by
    rw [← hL2_eq]; simp only [Cp, up0, Φp, Real.cosh_eq]
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => Real.exp (k * x) * Real.exp x).intervalIntegrable 0 L2)
      ((by fun_prop : Continuous fun x => Real.exp (k * x) * Real.exp (-x)).intervalIntegrable 0 L2),
      ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hSp0 : Sp k L2 = (up0 - vp) / 2 := by
    rw [← hL2_eq]; simp only [Sp, up0, Φp, Real.sinh_eq]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => Real.exp (k * x) * Real.exp x).intervalIntegrable 0 L2)
      ((by fun_prop : Continuous fun x => Real.exp (k * x) * Real.exp (-x)).intervalIntegrable 0 L2),
      ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hCm0 : Cm k L1 = (um + vm0) / 2 := by
    rw [← hL1_eq]; simp only [Cm, Ψm, vm0, Real.cosh_eq]
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.exp y).intervalIntegrable 0 L1)
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.exp (-y)).intervalIntegrable 0 L1),
      ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hSm0 : Sm k L1 = (um - vm0) / 2 := by
    rw [← hL1_eq]; simp only [Sm, Ψm, vm0, Real.sinh_eq]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.exp y).intervalIntegrable 0 L1)
      ((by fun_prop : Continuous fun y => Real.exp (-k * y) * Real.exp (-y)).intervalIntegrable 0 L1),
      ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hF0 : 0 ≤ Fbox k L1 L2 := Fbox_nonneg hk hL1_0 hL2_0
  have hSp0_nn : 0 ≤ Sp k L2 := Sp_nonneg k hL2_0
  have hSm0_nn : 0 ≤ Sm k L1 := Sm_nonneg k hL1_0
  have hCp0_nn : 0 ≤ Cp k L2 := Cp_nonneg k hL2_0
  -- Algebraic monotonicity: replacing up ≥ up0 and vm ≤ vm0 increases F!
  set dp : ℝ := (up - up0) / 2
  set dm : ℝ := (vm0 - vm) / 2
  have hdp : 0 ≤ dp := by dsimp [dp]; linarith
  have hdm : 0 ≤ dm := by dsimp [dm]; linarith
  have h_id :
      (Sp_g + Sm_h) ^ 2 + 2 * (Sp_g + Sm_h) - 2 * Cp_g * Cm_h - Fbox k L1 L2 =
      dp ^ 2 + 2 * dp * (Sp k L2 + (1 - vm0)) +
      dm ^ 2 + 2 * dm * (Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp) := by
    simp only [Fbox, hCp_eq, hSp_eq, hCm_eq, hSm_eq, hCp0, hSp0, hCm0, hSm0, dp, dm]
    ring
  have h_diff_nn : 0 ≤ dp ^ 2 + 2 * dp * (Sp k L2 + (1 - vm0)) +
      dm ^ 2 + 2 * dm * (Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp) := by
    have h1 : 0 ≤ Sp k L2 + (1 - vm0) := by linarith
    have h2 : 0 ≤ Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp := by linarith
    nlinarith
  linarith

private lemma universal_deriv2_bound {f : ℝ → ℝ} {u v t k : ℝ}
    (hu : u ≤ t) (htv : t ≤ v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hf_pos : 0 < f t)
    (hf_nn : ∀ y ∈ Icc u v, 0 ≤ f y)
    (hf_ub : ∀ y ∈ Icc u v, f y ≤ f t * Real.exp (k * (y - t))) :
    let Cp_t := ∫ y in t..v, f y * Real.cosh (y - t)
    let Sp_t := ∫ y in t..v, f y * Real.sinh (y - t)
    let Cm_t := ∫ y in u..t, f y * Real.cosh (t - y)
    let Sm_t := ∫ y in u..t, f y * Real.sinh (t - y)
    (Cp_t + Cm_t) ^ 2 ≤
      2 * (Cm_t - Cp_t) ^ 2 + 2 * (Sp_t + Sm_t) ^ 2 + 4 * f t * (Sp_t + Sm_t) := by
  intro Cp_t Sp_t Cm_t Sm_t
  -- Normalize by f t > 0 and shift to 0: g(x) = f(t + x) / f(t) on [0, v - t], h(y) = f(t - y) / f(t) on [0, t - u]
  let g : ℝ → ℝ := fun x => f (t + x) / f t
  let h : ℝ → ℝ := fun y => f (t - y) / f t
  have hCp_eq : Cp_t / f t = ∫ x in (0 : ℝ)..(v - t), g x * Real.cosh x := by
    simp only [Cp_t, g]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_add_left (fun y => f y * Real.cosh (y - t) / f t) t (a := 0) (b := v - t)
    simpa [add_sub_cancel_left, mul_div_right_comm] using hsub.symm
  have hSp_eq : Sp_t / f t = ∫ x in (0 : ℝ)..(v - t), g x * Real.sinh x := by
    simp only [Sp_t, g]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_add_left (fun y => f y * Real.sinh (y - t) / f t) t (a := 0) (b := v - t)
    simpa [add_sub_cancel_left, mul_div_right_comm] using hsub.symm
  have hCm_eq : Cm_t / f t = ∫ y in (0 : ℝ)..(t - u), h y * Real.cosh y := by
    simp only [Cm_t, h]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_sub_left (fun y => f y * Real.cosh (t - y) / f t) t (a := 0) (b := t - u)
    simpa [sub_sub_cancel, mul_div_right_comm] using hsub.symm
  have hSm_eq : Sm_t / f t = ∫ y in (0 : ℝ)..(t - u), h y * Real.sinh y := by
    simp only [Sm_t, h]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_sub_left (fun y => f y * Real.sinh (t - y) / f t) t (a := 0) (b := t - u)
    simpa [sub_sub_cancel, mul_div_right_comm] using hsub.symm
  have hg_cont : ContinuousOn g (Icc 0 (v - t)) := by
    refine (hf_cont.comp (by fun_prop : Continuous fun x => t + x).continuousOn fun x hx => ?_).div_const _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_cont : ContinuousOn h (Icc 0 (t - u)) := by
    refine (hf_cont.comp (by fun_prop : Continuous fun y => t - y).continuousOn fun y hy => ?_).div_const _
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hg_nn : ∀ x ∈ Icc 0 (v - t), 0 ≤ g x := fun x hx =>
    div_nonneg (hf_nn (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩) hf_pos.le
  have hh_nn : ∀ y ∈ Icc 0 (t - u), 0 ≤ h y := fun y hy =>
    div_nonneg (hf_nn (t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) hf_pos.le
  have hg_ub : ∀ x ∈ Icc 0 (v - t), g x ≤ Real.exp (k * x) := fun x hx => by
    rw [show g x = f (t + x) / f t from rfl, div_le_iff₀ hf_pos, mul_comm]
    simpa [add_sub_cancel_left] using hf_ub (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_ub : ∀ y ∈ Icc 0 (t - u), h y ≤ Real.exp (-k * y) := fun y hy => by
    rw [show h y = f (t - y) / f t from rfl, div_le_iff₀ hf_pos, mul_comm]
    have := hf_ub (t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa [sub_sub_cancel_left, mul_neg, neg_mul] using this
  have hF : 0 ≤ (Sp_t / f t + Sm_t / f t) ^ 2 + 2 * (Sp_t / f t + Sm_t / f t) -
      2 * (Cp_t / f t) * (Cm_t / f t) := by
    by_cases hk : 0 ≤ k
    · rw [hCp_eq, hSp_eq, hCm_eq, hSm_eq]
      exact universal_quad_ineq_k_nonneg hk (sub_nonneg.mpr hu) (sub_nonneg.mpr htv)
        hg_cont hh_cont hg_nn hg_ub hh_nn hh_ub
    · push_neg at hk
      rw [hCp_eq, hSp_eq, hCm_eq, hSm_eq]
      have hsym := universal_quad_ineq_k_nonneg (neg_nonneg.mpr hk.le) (sub_nonneg.mpr htv) (sub_nonneg.mpr hu)
        hh_cont hg_cont hh_nn (fun y hy => by simpa using hh_ub y hy) hg_nn (fun x hx => by simpa using hg_ub x hx)
      linarith
  have h_mul := mul_nonneg hF (sq_nonneg (f t))
  have h_eq : ((Sp_t / f t + Sm_t / f t) ^ 2 + 2 * (Sp_t / f t + Sm_t / f t) -
      2 * (Cp_t / f t) * (Cm_t / f t)) * f t ^ 2 =
      (Sp_t + Sm_t) ^ 2 + 2 * f t * (Sp_t + Sm_t) - 2 * Cp_t * Cm_t := by
    field_simp [hf_pos.ne']; try ring
  rw [h_eq] at h_mul
  nlinarith [sq_nonneg (Cm_t - Cp_t)]

/-! ### Section 4: One-sided log-concave tail lemma `C_+ D_+ ≤ S_+^2` -/

private lemma one_sided_CD_le_S_sq {c d L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    let f : ℝ → ℝ := fun t => Real.exp (-c * (t + d) ^ 2)
    let C := ∫ t in (0 : ℝ)..L, f t * Real.cosh t
    let D := ∫ t in (0 : ℝ)..L, f t * (Real.cosh t - 1)
    let S := ∫ t in (0 : ℝ)..L, f t * Real.sinh t
    C * D ≤ S ^ 2 := by
  intro f C D S
  by_cases hL0 : L = 0
  · subst hL0; simp [C, D, S]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  -- Define survival function G(x) = ∫_x^L f(t) dt on [0, L]
  let G : ℝ → ℝ := fun x => ∫ t in x..L, f t
  have hG_deriv : ∀ x, HasDerivAt G (-f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hf_cont.intervalIntegrable x L)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG_deriv x).continuousAt
  have hGL : G L = 0 := intervalIntegral.integral_same
  have hG_pos : ∀ x ∈ Ico 0 L, 0 < G x := fun x hx =>
    intervalIntegral.integral_pos hx.2 hf_cont.continuousOn (fun t _ => (Real.exp_pos _).le)
      ⟨x, ⟨le_rfl, hx.2.le⟩, Real.exp_pos _⟩
  -- Step 1: Hazard rate f(x) / G(x) is increasing on [0, L), so G(0) G(x + y) ≤ G(x) G(y)!
  have hfG_mono : ∀ x y, 0 ≤ x → x ≤ y → y < L → f x * G y ≤ f y * G x := by
    intro x y _ hxy hyL
    have h1 : f x * G y = ∫ t in (0 : ℝ)..(L - y), f x * f (y + t) := by
      simp only [G]
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_left (fun s => f x * f s) y (a := 0) (b := L - y)
      simpa using this.symm
    have h2 : f y * G x = ∫ t in (0 : ℝ)..(L - x), f y * f (x + t) := by
      simp only [G]
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_left (fun s => f y * f s) x (a := 0) (b := L - x)
      simpa using this.symm
    rw [h1, h2]
    have h_le1 : ∫ t in (0 : ℝ)..(L - y), f x * f (y + t) ≤ ∫ t in (0 : ℝ)..(L - y), f y * f (x + t) := by
      apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hyL.le)
        ((by fun_prop : Continuous fun t => f x * f (y + t)).intervalIntegrable 0 (L - y))
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable 0 (L - y))
      intro t ht
      simp only [f]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -c * (y + d) ^ 2 + -c * (x + t + d) ^ 2 - (-c * (x + d) ^ 2 + -c * (y + t + d) ^ 2) =
          2 * c * (y - x) * t := by ring
      have hnn : 0 ≤ 2 * c * (y - x) * t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) (sub_nonneg.mpr hxy)) ht.1
      linarith
    have h_le2 : ∫ t in (0 : ℝ)..(L - y), f y * f (x + t) ≤ ∫ t in (0 : ℝ)..(L - x), f y * f (x + t) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable (μ := volume) 0 (L - y))
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable (μ := volume) (L - y) (L - x))
      have hnn : 0 ≤ ∫ t in (L - y)..(L - x), f y * f (x + t) :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      linarith
    exact le_trans h_le1 h_le2
  have hG_logconc : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ L → G 0 * G (x + y) ≤ G x * G y := by
    intro x y hx hy hxy
    by_cases hxyL : x + y = L
    · rw [hxyL, hGL, mul_zero]
      exact mul_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le)
    have hxy_lt : x + y < L := lt_of_le_of_ne hxy hxyL
    -- Show t ↦ G t / G (t + y) is monotone on [0, x]
    let q : ℝ → ℝ := fun t => G t / G (t + y)
    have hmono : MonotoneOn q (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hG_cont.continuousAt.div (hG_cont.continuousAt.comp (continuousAt_id.add continuousAt_const))
          hpos.ne').continuousWithinAt
      · intro t ht
        have htI := interior_subset ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [htI.1], by linarith [htI.2]⟩
        have hd1 := hG_deriv t
        have hd2 := (hG_deriv (t + y)).comp t ((hasDerivAt_id t).add_const y)
        exact (hd1.div hd2 hpos.ne').differentiableAt.differentiableWithinAt
      · intro t ht
        have htI := interior_subset ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [htI.1], by linarith [htI.2]⟩
        have hd1 := hG_deriv t
        have hd2 : HasDerivAt (fun s => G (s + y)) (-f (t + y)) t := by
          simpa [Function.comp_def, mul_one] using (hG_deriv (t + y)).comp t ((hasDerivAt_id t).add_const y)
        have hd : HasDerivAt q ((-f t * G (t + y) - G t * (-f (t + y))) / G (t + y) ^ 2) t :=
          hd1.div hd2 hpos.ne'
        rw [hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have h1 := hfG_mono t (t + y) htI.1 (by linarith) (by linarith [htI.2])
        linarith
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [q, zero_add] at hle
    have hpos1 : 0 < G y := hG_pos y ⟨hy, by linarith⟩
    have hpos2 : 0 < G (x + y) := hG_pos (x + y) ⟨by linarith, hxy_lt⟩
    rwa [div_le_div_iff₀ hpos1 hpos2] at hle
  -- Step 2: Integration by parts identities for G
  have hIBP_D : D = ∫ t in (0 : ℝ)..L, G t * Real.sinh t := by
    have hF : ∀ t, HasDerivAt (fun t => G t * (Real.cosh t - 1))
        (-f t * (Real.cosh t - 1) + G t * Real.sinh t) t := fun t => by
      exact ((hG_deriv t).mul ((Real.hasDerivAt_cosh t).sub_const 1)).congr_deriv (by ring)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((by fun_prop : Continuous fun t => -f t * (Real.cosh t - 1) + G t * Real.sinh t).intervalIntegrable 0 L)
    simp only [hGL, zero_mul, Real.cosh_zero, sub_self, mul_zero, sub_zero] at h_eq
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t => -f t * (Real.cosh t - 1)).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => G t * Real.sinh t).intervalIntegrable 0 L)] at h_eq
    have hneg : ∫ t in (0 : ℝ)..L, -f t * (Real.cosh t - 1) = -D := by
      simp only [D, neg_mul, intervalIntegral.integral_neg]
    linarith
  have hIBP_S : S = ∫ t in (0 : ℝ)..L, G t * Real.cosh t := by
    have hF : ∀ t, HasDerivAt (fun t => G t * Real.sinh t)
        (-f t * Real.sinh t + G t * Real.cosh t) t := fun t => by
      exact ((hG_deriv t).mul (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((by fun_prop : Continuous fun t => -f t * Real.sinh t + G t * Real.cosh t).intervalIntegrable 0 L)
    simp only [hGL, zero_mul, Real.sinh_zero, mul_zero, sub_zero] at h_eq
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t => -f t * Real.sinh t).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => G t * Real.cosh t).intervalIntegrable 0 L)] at h_eq
    have hneg : ∫ t in (0 : ℝ)..L, -f t * Real.sinh t = -S := by
      simp only [S, neg_mul, intervalIntegral.integral_neg]
    linarith
  -- Step 3: Integrate G(0) G(x + y) e^{x - y} ≤ G(x) G(y) e^{x - y} over x ∈ [0, L], y ∈ [0, L - x]!
  have h_double : G 0 * D ≤ (S + D) * (S - D) := by
    have h_Ge : ∫ x in (0 : ℝ)..L, G x * Real.exp x = S + D := by
      rw [hIBP_S, hIBP_D, ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t => G t * Real.cosh t).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun t => G t * Real.sinh t).intervalIntegrable 0 L)]
      congr 1; ext t; rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h_Gne : ∫ y in (0 : ℝ)..L, G y * Real.exp (-y) = S - D := by
      rw [hIBP_S, hIBP_D, ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t => G t * Real.cosh t).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun t => G t * Real.sinh t).intervalIntegrable 0 L)]
      congr 1; ext t; rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [← h_Ge, ← h_Gne]
    -- Outer integral: for each x ∈ [0, L], G(0) * ∫_0^{L-x} G(x+y) e^{x-y} dy ≤ G(x) e^x * ∫_0^L G(y) e^{-y} dy
    have h_inner : ∀ x ∈ Icc 0 L,
        G 0 * (∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y)) ≤
        (G x * Real.exp x) * (∫ y in (0 : ℝ)..L, G y * Real.exp (-y)) := by
      intro x hx
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h1 : ∫ y in (0 : ℝ)..(L - x), G 0 * (G (x + y) * Real.exp (x - y)) ≤
          ∫ y in (0 : ℝ)..(L - x), (G x * Real.exp x) * (G y * Real.exp (-y)) := by
        apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hx.2)
          ((by fun_prop : Continuous fun y => G 0 * (G (x + y) * Real.exp (x - y))).intervalIntegrable 0 (L - x))
          ((by fun_prop : Continuous fun y => (G x * Real.exp x) * (G y * Real.exp (-y))).intervalIntegrable 0 (L - x))
        intro y hy
        have hle := hG_logconc x y hx.1 hy.1 (by linarith [hy.2])
        have hexp : Real.exp (x - y) = Real.exp x * Real.exp (-y) := by
          rw [sub_eq_add_neg, Real.exp_add]
        rw [hexp]
        have hpos : 0 ≤ Real.exp x * Real.exp (-y) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hle hpos]
      have h2 : ∫ y in (0 : ℝ)..(L - x), (G x * Real.exp x) * (G y * Real.exp (-y)) ≤
          ∫ y in (0 : ℝ)..L, (G x * Real.exp x) * (G y * Real.exp (-y)) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun y => (G x * Real.exp x) * (G y * Real.exp (-y))).intervalIntegrable (μ := volume) 0 (L - x))
          ((by fun_prop : Continuous fun y => (G x * Real.exp x) * (G y * Real.exp (-y))).intervalIntegrable (μ := volume) (L - x) L)
        have hnn : 0 ≤ ∫ y in (L - x)..L, (G x * Real.exp x) * (G y * Real.exp (-y)) :=
          intervalIntegral.integral_nonneg (by linarith [hx.1]) fun y hy => by
            have hGx : 0 ≤ G x := intervalIntegral.integral_nonneg hx.2 fun _ _ => (Real.exp_pos _).le
            have hGy : 0 ≤ G y := intervalIntegral.integral_nonneg hy.2 fun _ _ => (Real.exp_pos _).le
            positivity
        linarith
      exact le_trans h1 h2
    -- Integrate h_inner over x ∈ [0, L], and identify LHS = G(0) * D via Fubini / IBP!
    have h_lhs : ∫ x in (0 : ℝ)..L, (∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y)) =
        ∫ t in (0 : ℝ)..L, G t * Real.sinh t := by
      -- Prove equality of the two functions of L by differentiating in L!
      -- Wait: G depends on L! Instead, substitute t = x + y in the inner integral:
      -- ∫_0^{L-x} G(x+y) e^{x-y} dy = e^{2x} ∫_x^L G(t) e^{-t} dt!
      have h_sub : ∀ x, ∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y) =
          Real.exp (2 * x) * ∫ t in x..L, G t * Real.exp (-t) := fun x => by
        rw [← intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun t => Real.exp (2 * x) * (G t * Real.exp (-t))) x (a := 0) (b := L - x)
        rw [add_zero, add_sub_cancel] at hcomp
        rw [← hcomp]
        congr 1; ext y
        rw [← mul_assoc, mul_comm (Real.exp (2 * x)), mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp_rw [h_sub]
      -- Now integrate by parts! Let H(x) = ∫_x^L G(t) e^{-t} dt, H'(x) = -G(x) e^{-x}, H(L) = 0!
      let H : ℝ → ℝ := fun x => ∫ t in x..L, G t * Real.exp (-t)
      have hH_deriv : ∀ x, HasDerivAt H (-(G x * Real.exp (-x))) x := fun x =>
        intervalIntegral.integral_hasDerivAt_left
          ((hG_cont.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable x L)
          ((hG_cont.mul (Real.continuous_exp.comp continuous_neg)).stronglyMeasurableAtFilter _ _)
          (hG_cont.mul (Real.continuous_exp.comp continuous_neg)).continuousAt
      have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH_deriv x).continuousAt
      have hF : ∀ x, HasDerivAt (fun x => (Real.exp (2 * x) - 1) / 2 * H x)
          (Real.exp (2 * x) * H x - (Real.exp (2 * x) - 1) / 2 * (G x * Real.exp (-x))) x := fun x => by
        have hd1 : HasDerivAt (fun x => (Real.exp (2 * x) - 1) / 2) (Real.exp (2 * x)) x := by
          have := ((Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).sub_const 1
          exact (this.div_const 2).congr_deriv (by ring)
        exact (hd1.mul (hH_deriv x)).congr_deriv (by ring)
      have h_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((by fun_prop : Continuous fun x => Real.exp (2 * x) * H x -
          (Real.exp (2 * x) - 1) / 2 * (G x * Real.exp (-x))).intervalIntegrable 0 L)
      have hHL : H L = 0 := intervalIntegral.integral_same
      simp only [hHL, mul_zero, zero_mul, Real.exp_zero, sub_self, zero_div, sub_zero] at h_ibp
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x => Real.exp (2 * x) * H x).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun x => (Real.exp (2 * x) - 1) / 2 * (G x * Real.exp (-x))).intervalIntegrable 0 L)] at h_ibp
      have h_eq2 : ∫ x in (0 : ℝ)..L, (Real.exp (2 * x) - 1) / 2 * (G x * Real.exp (-x)) =
          ∫ t in (0 : ℝ)..L, G t * Real.sinh t := by
        congr 1; ext t
        rw [Real.sinh_eq]
        have hmul_e : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by rw [← Real.exp_add]; ring_nf
        linear_combination G t / 2 * hmul_e
      linarith
    -- Integrate h_inner over x ∈ [0, L]
    have h_int_ineq :
        ∫ x in (0 : ℝ)..L, G 0 * (∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y)) ≤
        ∫ x in (0 : ℝ)..L, (G x * Real.exp x) * (∫ y in (0 : ℝ)..L, G y * Real.exp (-y)) := by
      have h_cont_lhs : Continuous (fun x => G 0 * ∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y)) := by
        have h_eq : (fun x => G 0 * ∫ y in (0 : ℝ)..(L - x), G (x + y) * Real.exp (x - y)) =
            fun x => G 0 * (Real.exp (2 * x) * ∫ t in x..L, G t * Real.exp (-t)) := by
          ext x; congr 1
          rw [← intervalIntegral.integral_const_mul]
          have hcomp := intervalIntegral.integral_comp_add_left
            (fun t => Real.exp (2 * x) * (G t * Real.exp (-t))) x (a := 0) (b := L - x)
          rw [add_zero, add_sub_cancel] at hcomp
          rw [← hcomp]
          congr 1; ext y
          rw [← mul_assoc, mul_comm (Real.exp (2 * x)), mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [h_eq]
        have hH_c : Continuous (fun x => ∫ t in x..L, G t * Real.exp (-t)) :=
          continuous_iff_continuousAt.mpr fun x =>
            (intervalIntegral.integral_hasDerivAt_left
              ((hG_cont.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable x L)
              ((hG_cont.mul (Real.continuous_exp.comp continuous_neg)).stronglyMeasurableAtFilter _ _)
              (hG_cont.mul (Real.continuous_exp.comp continuous_neg)).continuousAt).continuousAt
        exact continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH_c)
      exact intervalIntegral.integral_mono_on hL (h_cont_lhs.intervalIntegrable 0 L)
        (((hG_cont.mul Real.continuous_exp).mul_const _).intervalIntegrable 0 L) h_inner
    rw [intervalIntegral.integral_const_mul, h_lhs, ← hIBP_D, intervalIntegral.integral_mul_const] at h_int_ineq
    exact h_int_ineq
  have hCD : C = G 0 + D := by
    simp only [C, D, G]
    rw [← intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => f t * (Real.cosh t - 1)).intervalIntegrable 0 L)]
    congr 1; ext t; ring
  rw [hCD]
  nlinarith only [h_double]

/-! ### Section 5: Main log-concave Gaussian inequality `C * (C - A) ≤ (2 S)^2` -/

private lemma gaussian_cosh_sinh_ineq {c d u v : ℝ} (hc : 0 ≤ c) (hu : u < 0) (hv : 0 < v)
    (h_bal : ∫ y in u..v, Real.exp (-c * (y + d) ^ 2) * Real.sinh y = 0) :
    let f : ℝ → ℝ := fun y => Real.exp (-c * (y + d) ^ 2)
    let A := ∫ y in u..v, f y
    let C := ∫ y in u..v, f y * Real.cosh y
    let S2 := ∫ y in u..v, f y * |Real.sinh y|
    C * (C - A) ≤ S2 ^ 2 := by
  intro f A C S2
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  have huv : u ≤ v := by linarith
  -- Define g(t) = ∫_t^v f(y) sinh(y - t) dy + ∫_u^t f(y) sinh(t - y) dy
  let Cp_f : ℝ → ℝ := fun t => ∫ y in t..v, f y * Real.cosh (y - t)
  let Cm_f : ℝ → ℝ := fun t => ∫ y in u..t, f y * Real.cosh (t - y)
  let Sp_f : ℝ → ℝ := fun t => ∫ y in t..v, f y * Real.sinh (y - t)
  let Sm_f : ℝ → ℝ := fun t => ∫ y in u..t, f y * Real.sinh (t - y)
  let g : ℝ → ℝ := fun t => Sp_f t + Sm_f t
  -- Exact trigonometric identities using ∫ f sinh = 0!
  have hC_sum : ∀ t, Cp_f t + Cm_f t = C * Real.cosh t := fun t => by
    have h1 : ∀ y, f y * Real.cosh (t - y) = f y * Real.cosh (y - t) := fun y => by
      rw [← Real.cosh_neg (y - t), neg_sub]
    simp only [Cp_f, Cm_f]
    simp_rw [h1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * Real.cosh (y - t)).intervalIntegrable (μ := volume) u t)
      ((by fun_prop : Continuous fun y => f y * Real.cosh (y - t)).intervalIntegrable (μ := volume) t v)
    rw [add_comm, hadd]
    have hpt : ∀ y, f y * Real.cosh (y - t) =
        Real.cosh t * (f y * Real.cosh y) - Real.sinh t * (f y * Real.sinh y) := fun y => by
      rw [Real.cosh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.cosh t * (f y * Real.cosh y)).intervalIntegrable u v)
      ((by fun_prop : Continuous fun y => Real.sinh t * (f y * Real.sinh y)).intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [C, f] at h_bal ⊢
    rw [h_bal]; ring
  have hS_diff : ∀ t, Sp_f t - Sm_f t = -C * Real.sinh t := fun t => by
    have h1 : ∀ y, f y * Real.sinh (t - y) = -(f y * Real.sinh (y - t)) := fun y => by
      rw [show t - y = -(y - t) by ring, Real.sinh_neg]; ring
    simp only [Sp_f, Sm_f]
    simp_rw [h1]
    rw [intervalIntegral.integral_neg, sub_neg_eq_add]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * Real.sinh (y - t)).intervalIntegrable (μ := volume) u t)
      ((by fun_prop : Continuous fun y => f y * Real.sinh (y - t)).intervalIntegrable (μ := volume) t v)
    rw [add_comm, hadd]
    have hpt : ∀ y, f y * Real.sinh (y - t) =
        Real.cosh t * (f y * Real.sinh y) - Real.sinh t * (f y * Real.cosh y) := fun y => by
      rw [Real.sinh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.cosh t * (f y * Real.sinh y)).intervalIntegrable u v)
      ((by fun_prop : Continuous fun y => Real.sinh t * (f y * Real.cosh y)).intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [C, f] at h_bal ⊢
    rw [h_bal]; ring
  -- Express g, g', g'' cleanly using integrals without parameter inside integrand!
  let I_ch : ℝ → ℝ := fun t => ∫ y in u..t, f y * Real.cosh y
  let I_sh : ℝ → ℝ := fun t => ∫ y in u..t, f y * Real.sinh y
  have hIch_d : ∀ t, HasDerivAt I_ch (f t * Real.cosh t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hf_cont.mul Real.continuous_cosh).intervalIntegrable u t)
      ((hf_cont.mul Real.continuous_cosh).stronglyMeasurableAtFilter _ _)
      (hf_cont.mul Real.continuous_cosh).continuousAt
  have hIsh_d : ∀ t, HasDerivAt I_sh (f t * Real.sinh t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hf_cont.mul Real.continuous_sinh).intervalIntegrable u t)
      ((hf_cont.mul Real.continuous_sinh).stronglyMeasurableAtFilter _ _)
      (hf_cont.mul Real.continuous_sinh).continuousAt
  have hSm_eq : ∀ t, Sm_f t = Real.sinh t * I_ch t - Real.cosh t * I_sh t := fun t => by
    simp only [Sm_f, I_ch, I_sh]
    have hpt : ∀ y, f y * Real.sinh (t - y) =
        Real.sinh t * (f y * Real.cosh y) - Real.cosh t * (f y * Real.sinh y) := fun y => by
      rw [Real.sinh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.sinh t * (f y * Real.cosh y)).intervalIntegrable u t)
      ((by fun_prop : Continuous fun y => Real.cosh t * (f y * Real.sinh y)).intervalIntegrable u t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hCm_eq : ∀ t, Cm_f t = Real.cosh t * I_ch t - Real.sinh t * I_sh t := fun t => by
    simp only [Cm_f, I_ch, I_sh]
    have hpt : ∀ y, f y * Real.cosh (t - y) =
        Real.cosh t * (f y * Real.cosh y) - Real.sinh t * (f y * Real.sinh y) := fun y => by
      rw [Real.cosh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => Real.cosh t * (f y * Real.cosh y)).intervalIntegrable u t)
      ((by fun_prop : Continuous fun y => Real.sinh t * (f y * Real.sinh y)).intervalIntegrable u t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hg_eq : ∀ t, g t = 2 * Sm_f t - C * Real.sinh t := fun t => by
    have := hS_diff t; simp only [g]; linarith
  have hgp_eq : ∀ t, Cm_f t - Cp_f t = 2 * Cm_f t - C * Real.cosh t := fun t => by
    have := hC_sum t; linarith
  have hSm_d : ∀ t, HasDerivAt Sm_f (Cm_f t) t := fun t => by
    rw [show Sm_f = fun s => Real.sinh s * I_ch s - Real.cosh s * I_sh s from funext hSm_eq]
    refine (((Real.hasDerivAt_sinh t).mul (hIch_d t)).sub ((Real.hasDerivAt_cosh t).mul (hIsh_d t))).congr_deriv ?_
    rw [hCm_eq t]; ring
  have hCm_d : ∀ t, HasDerivAt Cm_f (Sm_f t + f t) t := fun t => by
    rw [show Cm_f = fun s => Real.cosh s * I_ch s - Real.sinh s * I_sh s from funext hCm_eq]
    refine (((Real.hasDerivAt_cosh t).mul (hIch_d t)).sub ((Real.hasDerivAt_sinh t).mul (hIsh_d t))).congr_deriv ?_
    rw [hSm_eq t]
    have := Real.cosh_sq_sub_sinh_sq t
    linear_combination f t * this
  have hg_d : ∀ t, HasDerivAt g (Cm_f t - Cp_f t) t := fun t => by
    rw [show g = fun s => 2 * Sm_f s - C * Real.sinh s from funext hg_eq]
    refine (((hSm_d t).const_mul 2).sub ((Real.hasDerivAt_sinh t).const_mul C)).congr_deriv ?_
    rw [hgp_eq t]
  have hgp_d : ∀ t, HasDerivAt (fun s => Cm_f s - Cp_f s) (g t + 2 * f t) t := fun t => by
    rw [show (fun s => Cm_f s - Cp_f s) = fun s => 2 * Cm_f s - C * Real.cosh s from funext hgp_eq]
    refine (((hCm_d t).const_mul 2).sub ((Real.hasDerivAt_cosh t).const_mul C)).congr_deriv ?_
    rw [hg_eq t]; ring
  -- Find m ∈ [u, v] where Cm_f m = Cp_f m (i.e. g'(m) = 0) by IVT!
  have hgp_cont : Continuous (fun s => Cm_f s - Cp_f s) :=
    continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt
  have hgp_u : Cm_f u - Cp_f u ≤ 0 := by
    have h1 : Cm_f u = 0 := intervalIntegral.integral_same
    have h2 : 0 ≤ Cp_f u := intervalIntegral.integral_nonneg huv fun y _ =>
      mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    linarith
  have hgp_v : 0 ≤ Cm_f v - Cp_f v := by
    have h1 : Cp_f v = 0 := intervalIntegral.integral_same
    have h2 : 0 ≤ Cm_f v := intervalIntegral.integral_nonneg huv fun y _ =>
      mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    linarith
  obtain ⟨m, ⟨hum, hmv⟩, hm_eq⟩ := intermediate_value_Icc huv hgp_cont.continuousOn ⟨hgp_u, hgp_v⟩
  -- Step A: At t = m, C^2 - A * cosh(m) * C ≤ g(m)^2 via one_sided_CD_le_S_sq!
  have hStepA : C ^ 2 - A * Real.cosh m * C ≤ g m ^ 2 := by
    -- Positive side [0, v - m]: y ↦ f(m + y) = exp(-c (y + (m + d))^2)
    have hpos_side := one_sided_CD_le_S_sq (d := m + d) hc (sub_nonneg.mpr hmv)
    have hneg_side := one_sided_CD_le_S_sq (d := -(m + d)) hc (sub_nonneg.mpr hum)
    -- Rewrite integrals on [0, v - m] and [0, m - u]
    have hCp_m : ∫ x in (0 : ℝ)..(v - m), Real.exp (-c * (x + (m + d)) ^ 2) * Real.cosh x = Cp_f m := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * Real.cosh (y - m)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      dsimp only [Cp_f]
      rw [← this]; congr 1; ext x; simp only [f]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hSp_m : ∫ x in (0 : ℝ)..(v - m), Real.exp (-c * (x + (m + d)) ^ 2) * Real.sinh x = Sp_f m := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * Real.sinh (y - m)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      dsimp only [Sp_f]
      rw [← this]; congr 1; ext x; simp only [f]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hDp_m : ∫ x in (0 : ℝ)..(v - m), Real.exp (-c * (x + (m + d)) ^ 2) * (Real.cosh x - 1) =
        Cp_f m - ∫ y in m..v, f y := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * (Real.cosh (y - m) - 1)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      have h1 : ∫ x in (0 : ℝ)..(v - m), Real.exp (-c * (x + (m + d)) ^ 2) * (Real.cosh x - 1) =
          ∫ y in m..v, f y * (Real.cosh (y - m) - 1) := by
        rw [← this]; congr 1; ext x; simp only [f]
        congr 1
        · congr 1; ring
        · congr 2; ring
      rw [h1]
      have hpt : ∀ y, f y * (Real.cosh (y - m) - 1) = f y * Real.cosh (y - m) - f y := fun y => by ring
      simp_rw [hpt]
      dsimp only [Cp_f]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * Real.cosh (y - m)).intervalIntegrable m v)
        (hf_cont.intervalIntegrable m v)]
    have hCm_m : ∫ x in (0 : ℝ)..(m - u), Real.exp (-c * (x + -(m + d)) ^ 2) * Real.cosh x = Cm_f m := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * Real.cosh (m - y)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
    have hSm_m : ∫ x in (0 : ℝ)..(m - u), Real.exp (-c * (x + -(m + d)) ^ 2) * Real.sinh x = Sm_f m := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * Real.sinh (m - y)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
    have hDm_m : ∫ x in (0 : ℝ)..(m - u), Real.exp (-c * (x + -(m + d)) ^ 2) * (Real.cosh x - 1) =
        Cm_f m - ∫ y in u..m, f y := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * (Real.cosh (m - y) - 1)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      have h1 : ∫ x in (0 : ℝ)..(m - u), Real.exp (-c * (m - x + d) ^ 2) * (Real.cosh x - 1) =
          ∫ y in u..m, f y * (Real.cosh (m - y) - 1) := by
        simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
      rw [h1]
      have hpt : ∀ y, f y * (Real.cosh (m - y) - 1) = f y * Real.cosh (m - y) - f y := fun y => by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * Real.cosh (m - y)).intervalIntegrable u m)
        (hf_cont.intervalIntegrable u m)]
    dsimp only at hpos_side hneg_side
    rw [hCp_m, hDp_m, hSp_m] at hpos_side
    rw [hCm_m, hDm_m, hSm_m] at hneg_side
    have hA_split : (∫ y in u..m, f y) + (∫ y in m..v, f y) = A :=
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable u m) (hf_cont.intervalIntegrable m v)
    have hC_m := hC_sum m
    have hS_m := hS_diff m
    have hch2 : Real.cosh m ^ 2 - Real.sinh m ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq m
    have hCp_eq_Cm : Cp_f m = Cm_f m := by linarith
    have hCp_val : Cp_f m = C * Real.cosh m / 2 := by linarith
    have hCm_val : Cm_f m = C * Real.cosh m / 2 := by linarith
    have h_sum2 : 2 * (Sp_f m ^ 2 + Sm_f m ^ 2) = g m ^ 2 + (C * Real.sinh m) ^ 2 := by
      simp only [g]
      linear_combination (Sp_f m - Sm_f m - C * Real.sinh m) * hS_m
    have hadd : Cp_f m * (Cp_f m - ∫ y in m..v, f y) + Cm_f m * (Cm_f m - ∫ y in u..m, f y) ≤
        Sp_f m ^ 2 + Sm_f m ^ 2 := add_le_add hpos_side hneg_side
    rw [hCp_val, hCm_val] at hadd
    have hlhs : 2 * (C * Real.cosh m / 2 * (C * Real.cosh m / 2 - ∫ y in m..v, f y) +
        C * Real.cosh m / 2 * (C * Real.cosh m / 2 - ∫ y in u..m, f y)) =
        C ^ 2 * Real.cosh m ^ 2 - A * Real.cosh m * C := by
      linear_combination -(C * Real.cosh m) * hA_split
    have hgoal_eq : C ^ 2 - A * Real.cosh m * C -
        (C ^ 2 * Real.cosh m ^ 2 - A * Real.cosh m * C - (C * Real.sinh m) ^ 2) = 0 := by
      linear_combination -C ^ 2 * hch2
    linarith only [hadd, hlhs, h_sum2, hgoal_eq]
  -- Step B: g(0)^2 - g(m)^2 ≥ A * C * (cosh m - 1) via universal_deriv2_bound!
  have hStepB : A * C * (Real.cosh m - 1) ≤ g 0 ^ 2 - g m ^ 2 := by
    let φ : ℝ → ℝ := fun t => g t ^ 2
    have hφ_d : ∀ t, HasDerivAt φ (2 * g t * (Cm_f t - Cp_f t)) t := fun t => by
      exact ((hg_d t).pow 2).congr_deriv (by norm_num; try ring)
    have hφ'_d : ∀ t, HasDerivAt (fun s => 2 * g s * (Cm_f s - Cp_f s))
        (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t) t := fun t => by
      exact (((hg_d t).const_mul 2).mul (hgp_d t)).congr_deriv (by ring)
    have hφ''_lb : ∀ t ∈ Icc u v, A * C * Real.cosh t ≤
        2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t := by
      intro t ht
      have hub := universal_deriv2_bound (k := -2 * c * (t + d)) ht.1 ht.2 hf_cont.continuousOn
        (Real.exp_pos _) (fun y _ => (Real.exp_pos _).le) fun y _ => by
          simp only [f]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : -c * (t + d) ^ 2 + -2 * c * (t + d) * (y - t) - -c * (y + d) ^ 2 =
              c * (y - t) ^ 2 := by ring
          nlinarith [sq_nonneg (y - t)]
      have h1 : A * C * Real.cosh t ≤ (C * Real.cosh t) ^ 2 := by
        have hA_le_C : A ≤ C := intervalIntegral.integral_mono_on huv (hf_cont.intervalIntegrable u v)
          ((hf_cont.mul Real.continuous_cosh).intervalIntegrable u v) fun y _ => by
            nlinarith [Real.one_le_cosh y, Real.exp_pos (-c * (y + d) ^ 2)]
        have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg huv fun y _ =>
          mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
        have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg huv fun y _ => (Real.exp_pos _).le
        have hch1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
        have hAC_le : A * C ≤ C * C := mul_le_mul_of_nonneg_right hA_le_C hC_nn
        have h1' : A * C * Real.cosh t ≤ C * C * Real.cosh t :=
          mul_le_mul_of_nonneg_right hAC_le (Real.cosh_pos t).le
        have h2' : C * C * Real.cosh t ≤ C * C * (Real.cosh t * Real.cosh t) := by
          have : Real.cosh t ≤ Real.cosh t * Real.cosh t := by nlinarith [Real.cosh_pos t]
          exact mul_le_mul_of_nonneg_left this (mul_nonneg hC_nn hC_nn)
        nlinarith
      dsimp only at hub
      change (Cp_f t + Cm_f t) ^ 2 ≤ 2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t at hub
      rw [hC_sum t] at hub
      exact le_trans h1 hub
    -- Compare ψ(t) = φ(t) - A * C * (t * sinh t - 2 * cosh t) ? Even simpler:
    -- Let ψ(t) = φ(t) - A * C * (t * sinh t - cosh t) if m ≥ 0, wait:
    -- Let ρ(t) = A * C * (t * sinh t - cosh t) has ρ'(t) = A * C * t * cosh t, ρ''(t) = A * C * (cosh t + t * sinh t) (too big!).
    -- Instead, compare φ'(t) with A * C * (sinh t - sinh m)!
    -- Look: (sinh t - sinh m)' = cosh t!!
    -- So on [0, m] (if m ≥ 0): φ'(t) - A * C * (sinh t - sinh m) is INCREASING and 0 at m, so ≤ 0 on [0, m]!
    -- Wait: ∫_0^m (sinh m - sinh t) dt = m * sinh m - (cosh m - 1) ≥ cosh m - 1!!
    have h_msh : Real.cosh m - 1 ≤ m * Real.sinh m - (Real.cosh m - 1) := by
      -- Prove 2 (cosh x - 1) ≤ x sinh x for ALL x ∈ ℝ!
      suffices h_all : ∀ x : ℝ, 0 ≤ x → 2 * (Real.cosh x - 1) ≤ x * Real.sinh x by
        by_cases hm0 : 0 ≤ m
        · linarith [h_all m hm0]
        · have := h_all (-m) (by linarith)
          rw [Real.cosh_neg, Real.sinh_neg] at this; linarith
      intro x hx
      let w : ℝ → ℝ := fun s => s * Real.sinh s - 2 * (Real.cosh s - 1)
      have hw0 : w 0 = 0 := by simp [w]
      have hw_d : ∀ s, HasDerivAt w (s * Real.cosh s - Real.sinh s) s := fun s =>
        (((hasDerivAt_id s).mul (Real.hasDerivAt_sinh s)).sub
          (((Real.hasDerivAt_cosh s).sub_const 1).const_mul 2)).congr_deriv (by dsimp only [id_eq]; ring)
      have hw'_d : ∀ s, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (s * Real.sinh s) s := fun s =>
        (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv
          (by dsimp only [id_eq]; ring)
      have hw'_nn : ∀ s, 0 ≤ s → 0 ≤ s * Real.cosh s - Real.sinh s := fun s hs => by
        have hmono : MonotoneOn (fun r => r * Real.cosh r - Real.sinh r) (Icc 0 s) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
          · exact fun r _ => (hw'_d r).differentiableAt.differentiableWithinAt
          · intro r hr; rw [(hw'_d r).deriv]
            have hr0 : 0 ≤ r := (interior_subset hr).1
            exact mul_nonneg hr0 (Real.sinh_nonneg_iff.mpr hr0)
        have := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
        simpa using this
      have hw_mono : MonotoneOn w (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact ((continuous_id.mul Real.continuous_sinh).sub
            (continuous_const.mul (Real.continuous_cosh.sub continuous_const))).continuousOn
        · exact fun s _ => (hw_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [(hw_d s).deriv]; exact hw'_nn s (interior_subset hs).1
      have := hw_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      linarith [hw0]
    by_cases hm0 : 0 ≤ m
    · -- Case 0 ≤ m: φ'(t) - A*C*(sinh t - sinh m) is monotone on [0, m] and = 0 at m, so ≤ 0 on [0, m]
      let ψ : ℝ → ℝ := fun t => 2 * g t * (Cm_f t - Cp_f t) - A * C * (Real.sinh t - Real.sinh m)
      have hψm : ψ m = 0 := by simp [ψ, hm_eq]
      have hψ_mono : MonotoneOn ψ (Icc 0 m) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
        · exact fun t _ => ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const _).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const _).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ψ
              (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t - A * C * Real.cosh t) t :=
            ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const (Real.sinh m)).const_mul (A * C))).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [hφ''_lb t ⟨by linarith [htI.1], by linarith [htI.2]⟩]
      -- So φ(t) - A * C * (cosh t - t * sinh m) is antitone on [0, m]!
      let ξ : ℝ → ℝ := fun t => φ t - A * C * (Real.cosh t - t * Real.sinh m)
      have hξ_anti : AntitoneOn ξ (Icc 0 m) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 m)
        · exact fun t _ => ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ξ (ψ t) t := by
            refine ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
              ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).congr_deriv ?_
            simp only [ψ]; ring
          rw [hd.deriv]
          have := hψ_mono htI ⟨hm0, le_rfl⟩ htI.2
          linarith [hψm]
      have hle := hξ_anti ⟨le_rfl, hm0⟩ ⟨hm0, le_rfl⟩ hm0
      simp only [ξ, φ, Real.cosh_zero, zero_mul, sub_zero] at hle
      have hAC : 0 ≤ A * C := mul_nonneg
        (intervalIntegral.integral_nonneg huv fun _ _ => (Real.exp_pos _).le)
        (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h_msh hAC]
    · -- Case m < 0: symmetric on [m, 0]!
      push_neg at hm0
      let ψ : ℝ → ℝ := fun t => 2 * g t * (Cm_f t - Cp_f t) - A * C * (Real.sinh t - Real.sinh m)
      have hψm : ψ m = 0 := by simp [ψ, hm_eq]
      have hψ_mono : MonotoneOn ψ (Icc m 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc m 0)
        · exact fun t _ => ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const _).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const _).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ψ
              (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t - A * C * Real.cosh t) t :=
            ((hφ'_d t).sub (((Real.hasDerivAt_sinh t).sub_const (Real.sinh m)).const_mul (A * C))).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [hφ''_lb t ⟨by linarith [htI.1], by linarith [htI.2]⟩]
      let ξ : ℝ → ℝ := fun t => φ t - A * C * (Real.cosh t - t * Real.sinh m)
      have hξ_mono : MonotoneOn ξ (Icc m 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc m 0)
        · exact fun t _ => ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ξ (ψ t) t := by
            refine ((hφ_d t).sub (((Real.hasDerivAt_cosh t).sub
              ((hasDerivAt_id t).mul_const (Real.sinh m))).const_mul (A * C))).congr_deriv ?_
            simp only [ψ]; ring
          rw [hd.deriv]
          have := hψ_mono ⟨le_rfl, hm0.le⟩ htI htI.1
          linarith [hψm]
      have hle := hξ_mono ⟨le_rfl, hm0.le⟩ ⟨hm0.le, le_rfl⟩ hm0.le
      simp only [ξ, φ, Real.cosh_zero, zero_mul, sub_zero] at hle
      have hAC : 0 ≤ A * C := mul_nonneg
        (intervalIntegral.integral_nonneg huv fun _ _ => (Real.exp_pos _).le)
        (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h_msh hAC]
  -- Step C: Identify g 0 = S2!
  have hg0 : g 0 = S2 := by
    simp only [g, Sp_f, Sm_f, S2, sub_zero, zero_sub]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * |Real.sinh y|).intervalIntegrable (μ := volume) u 0)
      ((by fun_prop : Continuous fun y => f y * |Real.sinh y|).intervalIntegrable (μ := volume) 0 v)).symm
    rw [hsplit, add_comm]
    congr 1
    · apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [uIcc_of_le hu.le] at hy
      rw [Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hy.2)]
    · apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [uIcc_of_le hv.le] at hy
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hy.1)]
  rw [← hg0]
  linarith [hStepA, hStepB]

/-! ### Section 6: Connect `truncGaussian`, `dTV`, `dH` to `gaussian_cosh_sinh_ineq` -/

private lemma truncGaussian_eq_exp_div (m a b x : ℝ) :
    OMA.S_mo_184460.truncGaussian m a b x =
      (Icc a b).indicator (fun y => Real.exp (-(y - m) ^ 2 / 2)) x /
        ∫ y in Icc a b, Real.exp (-(y - m) ^ 2 / 2) := by
  simp only [OMA.S_mo_184460.truncGaussian]
  have hfun : ProbabilityTheory.gaussianPDFReal m 1 =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := by
    ext y; simp [ProbabilityTheory.gaussianPDFReal]
  rw [hfun, integral_const_mul]
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  by_cases hx : x ∈ Icc a b
  · simp only [indicator_of_mem hx]
    exact mul_div_mul_left _ _ hc.ne'
  · simp [indicator_of_notMem hx]

private lemma integral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Icc a b, f y = ∫ y in a..b, f y := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo]

private lemma integral_indicator_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Icc a b).indicator f x = ∫ x in a..b, f x := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_intervalIntegral hab]

private lemma dTV_symm (p q : ℝ → ℝ) :
    OMA.S_mo_184460.dTV p q = OMA.S_mo_184460.dTV q p := by
  simp only [OMA.S_mo_184460.dTV]
  congr 1; congr 1; ext x; exact abs_sub_comm (p x) (q x)

private lemma dH_symm (p q : ℝ → ℝ) :
    OMA.S_mo_184460.dH p q = OMA.S_mo_184460.dH q p := by
  simp only [OMA.S_mo_184460.dH]
  congr 1; congr 1; congr 1; ext x; ring

private lemma main_pos {μ a b : ℝ} (hμ : 0 < μ) (hab : a < b) :
    OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ^ 2 ≤
        OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ∧
      OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ≤
        OMA.S_mo_184460.dTV (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) := by
  set p := OMA.S_mo_184460.truncGaussian (-μ) a b
  set q := OMA.S_mo_184460.truncGaussian μ a b
  set Am : ℝ := ∫ x in a..b, Real.exp (-x ^ 2 / 2 - μ * x)
  set Ap : ℝ := ∫ x in a..b, Real.exp (-x ^ 2 / 2 + μ * x)
  have hcont_m : Continuous (fun x => Real.exp (-x ^ 2 / 2 - μ * x)) :=
    Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).sub (continuous_const.mul continuous_id))
  have hcont_p : Continuous (fun x => Real.exp (-x ^ 2 / 2 + μ * x)) :=
    Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).add (continuous_const.mul continuous_id))
  have hAm_pos : 0 < Am := intervalIntegral.integral_pos hab hcont_m.continuousOn
    (fun _ _ => (Real.exp_pos _).le) ⟨a, ⟨le_rfl, hab.le⟩, Real.exp_pos _⟩
  have hAp_pos : 0 < Ap := intervalIntegral.integral_pos hab hcont_p.continuousOn
    (fun _ _ => (Real.exp_pos _).le) ⟨a, ⟨le_rfl, hab.le⟩, Real.exp_pos _⟩
  -- Rewrite p and q in terms of Am, Ap (canceling exp(-μ^2 / 2))
  have hp_eq : ∀ x, p x = (Icc a b).indicator (fun y => Real.exp (-y ^ 2 / 2 - μ * y) / Am) x := fun x => by
    simp only [p, truncGaussian_eq_exp_div]
    have hfac : ∀ y, Real.exp (-(y - -μ) ^ 2 / 2) = Real.exp (-μ ^ 2 / 2) * Real.exp (-y ^ 2 / 2 - μ * y) := fun y => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfac]
    rw [integral_Icc_eq_intervalIntegral hab.le, intervalIntegral.integral_const_mul]
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx]; rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    · simp [indicator_of_notMem hx]
  have hq_eq : ∀ x, q x = (Icc a b).indicator (fun y => Real.exp (-y ^ 2 / 2 + μ * y) / Ap) x := fun x => by
    simp only [q, truncGaussian_eq_exp_div]
    have hfac : ∀ y, Real.exp (-(y - μ) ^ 2 / 2) = Real.exp (-μ ^ 2 / 2) * Real.exp (-y ^ 2 / 2 + μ * y) := fun y => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfac]
    rw [integral_Icc_eq_intervalIntegral hab.le, intervalIntegral.integral_const_mul]
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx]; rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    · simp [indicator_of_notMem hx]
  -- Define x0 = log(Ap / Am) / (2 * μ)
  set x0 : ℝ := Real.log (Ap / Am) / (2 * μ)
  have hexp_x0 : Real.exp (2 * μ * x0) = Ap / Am := by
    simp only [x0]
    rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (div_pos hAp_pos hAm_pos)]
  have hexp_pos : Real.exp (μ * x0) = Real.sqrt (Ap / Am) := by
    have hsq : Real.exp (μ * x0) ^ 2 = Ap / Am := by
      rw [← Real.exp_nat_mul]; simpa [mul_assoc] using hexp_x0
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hexp_neg : Real.exp (-μ * x0) = Real.sqrt (Am / Ap) := by
    rw [show -μ * x0 = -(μ * x0) by ring, Real.exp_neg, hexp_pos, ← Real.sqrt_inv, inv_div]
  set Z : ℝ := Real.sqrt (Am * Ap)
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr (mul_pos hAm_pos hAp_pos)
  have hAm_Z : Real.exp (-μ * x0) / Am = 1 / Z := by
    rw [hexp_neg, div_eq_div_iff hAm_pos.ne' hZ_pos.ne']
    have : Real.sqrt (Am / Ap) * Real.sqrt (Am * Ap) = Am := by
      rw [← Real.sqrt_mul (div_pos hAm_pos hAp_pos).le]
      have h1 : Am / Ap * (Am * Ap) = Am ^ 2 := by field_simp [hAp_pos.ne']; try ring
      rw [h1, Real.sqrt_sq hAm_pos.le]
    simpa [Z] using this
  have hAp_Z : Real.exp (μ * x0) / Ap = 1 / Z := by
    rw [hexp_pos, div_eq_div_iff hAp_pos.ne' hZ_pos.ne']
    have : Real.sqrt (Ap / Am) * Real.sqrt (Am * Ap) = Ap := by
      rw [← Real.sqrt_mul (div_pos hAp_pos hAm_pos).le]
      have h1 : Ap / Am * (Am * Ap) = Ap ^ 2 := by field_simp [hAm_pos.ne']; try ring
      rw [h1, Real.sqrt_sq hAp_pos.le]
    simpa [Z] using this
  -- Change of variables y = μ * (x - x0), u = μ * (a - x0), v = μ * (b - x0)
  set u : ℝ := μ * (a - x0)
  set v : ℝ := μ * (b - x0)
  set c : ℝ := 1 / (2 * μ ^ 2)
  set d : ℝ := μ * x0
  have hc : 0 ≤ c := by positivity
  let f : ℝ → ℝ := fun y => Real.exp (-c * (y + d) ^ 2)
  have hf_eq : ∀ x, Real.exp (-x ^ 2 / 2) = f (μ * (x - x0)) := fun x => by
    simp only [f, c, d]; congr 1; field_simp [hμ.ne']; try ring
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  -- Compute ∫_u^v f(y) e^{-y} dy = μ * Z and ∫_u^v f(y) e^y dy = μ * Z!
  have h_int_em : ∫ y in u..v, f y * Real.exp (-y) = μ * Z := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun z => f (z - μ * x0) * Real.exp (-(z - μ * x0))) hμ.ne' (a := a) (b := b)
    have h1 : ∫ y in u..v, f y * Real.exp (-y) =
        μ * ∫ x in a..b, Real.exp (-x ^ 2 / 2) * Real.exp (-μ * (x - x0)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * Real.exp (-z)) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * Real.exp (-(z - μ * x0))) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x, neg_mul]
    rw [h1]
    have h2 : ∀ x, Real.exp (-x ^ 2 / 2) * Real.exp (-μ * (x - x0)) =
        Real.exp (μ * x0) * Real.exp (-x ^ 2 / 2 - μ * x) := fun x => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have h3 : Real.exp (μ * x0) * Am = Z := by
      have hsq : (Real.exp (μ * x0) * Am) ^ 2 = Z ^ 2 := by
        rw [mul_pow, hexp_pos, Real.sq_sqrt (div_pos hAp_pos hAm_pos).le,
          Real.sq_sqrt (mul_pos hAm_pos hAp_pos).le]
        field_simp [hAm_pos.ne']; try ring
      have hnn : 0 ≤ Real.exp (μ * x0) * Am := mul_nonneg (Real.exp_pos _).le hAm_pos.le
      nlinarith [hZ_pos]
    rw [h3]
  have h_int_ep : ∫ y in u..v, f y * Real.exp y = μ * Z := by
    have h1 : ∫ y in u..v, f y * Real.exp y =
        μ * ∫ x in a..b, Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - x0)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * Real.exp z) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * Real.exp (z - μ * x0)) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    rw [h1]
    have h2 : ∀ x, Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - x0)) =
        Real.exp (-μ * x0) * Real.exp (-x ^ 2 / 2 + μ * x) := fun x => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have h3 : Real.exp (-μ * x0) * Ap = Z := by
      have hsq : (Real.exp (-μ * x0) * Ap) ^ 2 = Z ^ 2 := by
        rw [mul_pow, hexp_neg, Real.sq_sqrt (div_pos hAm_pos hAp_pos).le,
          Real.sq_sqrt (mul_pos hAm_pos hAp_pos).le]
        field_simp [hAp_pos.ne']; try ring
      have hnn : 0 ≤ Real.exp (-μ * x0) * Ap := mul_nonneg (Real.exp_pos _).le hAp_pos.le
      nlinarith [hZ_pos]
    rw [h3]
  -- Deduce ∫_u^v f sinh = 0, ∫_u^v f cosh = μ * Z, and u < 0 < v!
  have h_bal : ∫ y in u..v, f y * Real.sinh y = 0 := by
    have hpt : ∀ y, f y * Real.sinh y = (f y * Real.exp y - f y * Real.exp (-y)) / 2 := fun y => by
      rw [Real.sinh_eq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * Real.exp y).intervalIntegrable u v)
        ((by fun_prop : Continuous fun y => f y * Real.exp (-y)).intervalIntegrable u v)]
    rw [h_int_ep, h_int_em]; ring
  have h_C : ∫ y in u..v, f y * Real.cosh y = μ * Z := by
    have hpt : ∀ y, f y * Real.cosh y = (f y * Real.exp y + f y * Real.exp (-y)) / 2 := fun y => by
      rw [Real.cosh_eq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y => f y * Real.exp y).intervalIntegrable u v)
        ((by fun_prop : Continuous fun y => f y * Real.exp (-y)).intervalIntegrable u v)]
    rw [h_int_ep, h_int_em]; ring
  have huv_lt : u < v := mul_lt_mul_of_pos_left (sub_lt_sub_right hab x0) hμ
  have hu_neg : u < 0 := by
    by_contra hge; push_neg at hge
    have hpos : 0 < ∫ y in u..v, f y * Real.sinh y :=
      intervalIntegral.integral_pos huv_lt (hf_cont.mul Real.continuous_sinh).continuousOn
        (fun y hy => mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr (le_trans hge hy.1.le)))
        ⟨v, ⟨huv_lt.le, le_rfl⟩, mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr (lt_of_le_of_lt hge huv_lt))⟩
    linarith
  have hv_pos : 0 < v := by
    by_contra hle; push_neg at hle
    have hneg : 0 < ∫ y in u..v, -(f y * Real.sinh y) :=
      intervalIntegral.integral_pos huv_lt (hf_cont.mul Real.continuous_sinh).neg.continuousOn
        (fun y hy => by
          have : Real.sinh y ≤ 0 := Real.sinh_nonpos_iff.mpr (le_trans hy.2 hle)
          nlinarith [Real.exp_pos (-c * (y + d) ^ 2)])
        ⟨u, ⟨le_rfl, huv_lt.le⟩, by
          have : Real.sinh u < 0 := Real.sinh_neg_iff.mpr (lt_of_lt_of_le huv_lt hle)
          nlinarith [Real.exp_pos (-c * (u + d) ^ 2)]⟩
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  -- Express dTV(p, q) and dH(p, q)^2 in terms of A, C, S2!
  set A : ℝ := ∫ y in u..v, f y
  set C : ℝ := ∫ y in u..v, f y * Real.cosh y
  set S2 : ℝ := ∫ y in u..v, f y * |Real.sinh y|
  have hC_pos : 0 < C := by rw [show C = μ * Z from h_C]; positivity
  have hdTV_eq : OMA.S_mo_184460.dTV p q = S2 / C := by
    simp only [OMA.S_mo_184460.dTV]
    have hpt : ∀ x, |p x - q x| = (Icc a b).indicator
        (fun x => 2 * Real.exp (-x ^ 2 / 2) * |Real.sinh (μ * (x - x0))| / Z) x := fun x => by
      rw [hp_eq x, hq_eq x]
      by_cases hx : x ∈ Icc a b
      · simp only [indicator_of_mem hx]
        have h1 : Real.exp (-x ^ 2 / 2 - μ * x) / Am =
            Real.exp (-x ^ 2 / 2) * Real.exp (-μ * (x - x0)) / Z := by
          have : Real.exp (-x ^ 2 / 2 - μ * x) = Real.exp (-x ^ 2 / 2) * Real.exp (-μ * (x - x0)) * Real.exp (-μ * x0) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [this, mul_div_assoc, hAm_Z]; ring
        have h2 : Real.exp (-x ^ 2 / 2 + μ * x) / Ap =
            Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - x0)) / Z := by
          have : Real.exp (-x ^ 2 / 2 + μ * x) = Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - x0)) * Real.exp (μ * x0) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [this, mul_div_assoc, hAp_Z]; ring
        rw [h1, h2, ← sub_div, abs_div, abs_of_pos hZ_pos]
        congr 1
        have hsub : Real.exp (-x ^ 2 / 2) * Real.exp (-μ * (x - x0)) -
            Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - x0)) =
            -(2 * Real.exp (-x ^ 2 / 2) * Real.sinh (μ * (x - x0))) := by
          rw [Real.sinh_eq]; ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos (by positivity)]
      · simp [indicator_of_notMem hx]
    simp_rw [hpt, integral_indicator_Icc hab.le, intervalIntegral.integral_div]
    have hS2_eq : S2 = μ * ∫ x in a..b, Real.exp (-x ^ 2 / 2) * |Real.sinh (μ * (x - x0))| := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * |Real.sinh z|) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * |Real.sinh (z - μ * x0)|) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      simp only [S2]
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    have h_mul2 : ∫ x in a..b, 2 * Real.exp (-x ^ 2 / 2) * |Real.sinh (μ * (x - x0))| =
        2 * ∫ x in a..b, Real.exp (-x ^ 2 / 2) * |Real.sinh (μ * (x - x0))| := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    rw [h_mul2, show C = μ * Z from h_C, hS2_eq]
    field_simp [hμ.ne', hZ_pos.ne']; try ring
  have hdH_rad : (1 / 2 : ℝ) * ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = (C - A) / C := by
    have hpt : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = (Icc a b).indicator
        (fun x => Real.exp (-x ^ 2 / 2 - μ * x) / Am + Real.exp (-x ^ 2 / 2 + μ * x) / Ap -
          2 * Real.exp (-x ^ 2 / 2) / Z) x := fun x => by
      rw [hp_eq x, hq_eq x]
      by_cases hx : x ∈ Icc a b
      · simp only [indicator_of_mem hx]
        have hp_nn : 0 ≤ Real.exp (-x ^ 2 / 2 - μ * x) / Am := div_nonneg (Real.exp_pos _).le hAm_pos.le
        have hq_nn : 0 ≤ Real.exp (-x ^ 2 / 2 + μ * x) / Ap := div_nonneg (Real.exp_pos _).le hAp_pos.le
        rw [sub_sq, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn, mul_assoc, ← Real.sqrt_mul hp_nn]
        have hprod : Real.exp (-x ^ 2 / 2 - μ * x) / Am * (Real.exp (-x ^ 2 / 2 + μ * x) / Ap) =
            (Real.exp (-x ^ 2 / 2) / Z) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (mul_pos hAm_pos hAp_pos).le, div_mul_div_comm, ← Real.exp_add,
            ← Real.exp_nat_mul]
          congr 1; congr 1; ring
        rw [hprod, Real.sqrt_sq (div_nonneg (Real.exp_pos _).le hZ_pos.le)]
        ring
      · simp [indicator_of_notMem hx]
    simp_rw [hpt, integral_indicator_Icc hab.le]
    have hi1 : IntervalIntegrable (fun x => Real.exp (-x ^ 2 / 2 - μ * x) / Am) volume a b :=
      (hcont_m.div_const Am).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => Real.exp (-x ^ 2 / 2 + μ * x) / Ap) volume a b :=
      (hcont_p.div_const Ap).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x => 2 * Real.exp (-x ^ 2 / 2) / Z) volume a b :=
      (((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).const_mul 2).div_const Z).intervalIntegrable a b
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, div_self hAm_pos.ne', div_self hAp_pos.ne']
    have hA_eq : A = μ * ∫ x in a..b, Real.exp (-x ^ 2 / 2) := by
      have hsub := intervalIntegral.integral_comp_sub_right f (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left (fun z => f (z - μ * x0)) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      simp only [A]
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    rw [show C = μ * Z from h_C, hA_eq]
    field_simp [hμ.ne', hZ_pos.ne']
    try ring
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg huv_lt.le fun _ _ => (Real.exp_pos _).le
  have hA_le_C : A ≤ C := intervalIntegral.integral_mono_on huv_lt.le (hf_cont.intervalIntegrable u v)
    ((hf_cont.mul Real.continuous_cosh).intervalIntegrable u v) fun y _ => by
      nlinarith [Real.one_le_cosh y, Real.exp_pos (-c * (y + d) ^ 2)]
  have hS2_nn : 0 ≤ S2 := intervalIntegral.integral_nonneg huv_lt.le fun y _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hdH_eq : OMA.S_mo_184460.dH p q = Real.sqrt ((C - A) / C) := by
    simp only [OMA.S_mo_184460.dH, hdH_rad]
  have hdH_sq : OMA.S_mo_184460.dH p q ^ 2 = (C - A) / C := by
    rw [hdH_eq, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hA_le_C) hC_pos.le)]
  constructor
  · -- dH^2 ≤ dH (since 0 ≤ dH ≤ 1)
    have hdH_le1 : OMA.S_mo_184460.dH p q ≤ 1 := by
      rw [hdH_eq]
      exact Real.sqrt_le_one.mpr ((div_le_one hC_pos).mpr (by linarith))
    have hdH_nn : 0 ≤ OMA.S_mo_184460.dH p q := by rw [hdH_eq]; exact Real.sqrt_nonneg _
    nlinarith only [hdH_le1, hdH_nn]
  · -- dH ≤ dTV (from C * (C - A) ≤ S2^2!)
    have hkey := gaussian_cosh_sinh_ineq hc hu_neg hv_pos h_bal
    rw [hdH_eq, hdTV_eq]
    rw [Real.sqrt_le_left (div_nonneg hS2_nn hC_pos.le), div_pow, div_le_div_iff₀ hC_pos (sq_pos_of_pos hC_pos)]
    calc (C - A) * C ^ 2 = C * (C - A) * C := by ring
      _ ≤ S2 ^ 2 * C := mul_le_mul_of_nonneg_right hkey hC_pos.le

end OMA_mo_184460_Aux

theorem OMA.solution : type_of% @OMA.S_mo_184460.main := by
  intro μ a b hab
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hsym := OMA_mo_184460_Aux.main_pos (neg_pos.mpr hμ) hab
    simpa only [neg_neg, OMA_mo_184460_Aux.dH_symm, OMA_mo_184460_Aux.dTV_symm] using hsym
  · simp [OMA.S_mo_184460.dH, OMA.S_mo_184460.dTV]
  · exact OMA_mo_184460_Aux.main_pos hμ hab
