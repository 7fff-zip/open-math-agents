import OMAStatements.S_mo_288570
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Matrix OMA.S_mo_288570
open scoped Matrix ComplexOrder

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/- The last diagonal of the sum of the two absolute values is quadratic in t.
   A unitary change of coordinates exhibits a two-dimensional block whose
   absolute value has last diagonal at least t. -/
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288570.main) := by
  intro h
  obtain ⟨c, hc, h⟩ := h 3
  let t : ℝ := 1 / (1 + 4 * c)
  let r : ℝ := Real.sqrt (t ^ 2 + 8)
  let b : ℝ := Real.sqrt (1 + t ^ 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hr2 : r ^ 2 = t ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  let A : Mat := !![1, 0, 0; 0, -1, t; 0, t, -(t : ℂ)^2]
  let AA : Mat := !![1, 0, 0; 0, 1, -t; 0, -t, (t : ℂ)^2]
  let B : Mat := !![0, 1, t; 1, 0, 0; t, 0, 0]
  let BB : Mat := (1 / b) • (B * B)
  let P : Mat := !![1/2, -1/2, 0; -1/2, 1/2, 0; 0, 0, 0]
  let Q : Mat := !![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 1]
  let T : Mat := !![0, 0, -1; 0, 0, -1; -1, -1, t]
  let K : Mat := !![2, 2, -t; 2, 2, -t; -t, -t, 4 + (t : ℂ)^2]
  let S : Mat := (2 : ℝ) • P + t • T
  let H : Mat := (2 : ℝ) • P + (t/r) • K
  let U : Mat := diagonal ![1, Complex.I, Complex.I]
  let AB : Mat := U * H * Uᴴ
  have hA : Aᴴ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hB : Bᴴ = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, conjTranspose_apply]
  have hP : Pᴴ = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, conjTranspose_apply]
  have hQ : Qᴴ = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, conjTranspose_apply]
  have hT : Tᴴ = T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, conjTranspose_apply]
  have hS : Sᴴ = S := by simp [S, conjTranspose_add, conjTranspose_smul, hP, hT]
  have hU : Uᴴ * U = 1 := by
    unfold U
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.I_mul_I]
  have hU' : U * Uᴴ = 1 := by
    unfold U
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.I_mul_I]
  have hAA : IsAbsoluteValue A AA := by
    constructor
    · let d : Mat := diagonal ![1, 0, 0]
      let v : Fin 3 → ℂ := ![0, 1, -t]
      have hd : d.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> simp)
      have he : AA = d + vecMulVec v (star v) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [AA, d, v, vecMulVec, pow_two]
      rw [he]
      exact hd.add (posSemidef_vecMulVec_self_star v)
    · rw [hA]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, AA, mul_apply, Fin.sum_univ_three]
  have hBB : IsAbsoluteValue B BB := by
    have pos : (B * B).PosSemidef := by
      simpa only [hB] using posSemidef_conjTranspose_mul_self B
    constructor
    · exact pos.smul (by positivity : 0 ≤ 1 / b)
    · have square : (B * B) * (B * B) = (1 + t ^ 2) • (B * B) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Complex.real_smul] <;> ring
      have coef : (1 / b) * ((1 / b) * (1 + t ^ 2)) = 1 := by
        field_simp
        nlinarith
      rw [hB]
      simp only [BB, smul_mul_assoc, mul_smul_comm, smul_smul, square, coef, one_smul]
  have hPP : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, mul_apply, Fin.sum_univ_three] <;> ring
  have hQQ : Q * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, mul_apply, Fin.sum_univ_three] <;> ring
  have hPK : P * K = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, K, mul_apply, Fin.sum_univ_three] <;> ring
  have hKP : K * P = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, K, mul_apply, Fin.sum_univ_three] <;> ring
  have hPT : P * T = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, T, mul_apply, Fin.sum_univ_three] <;> ring
  have hTP : T * P = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, T, mul_apply, Fin.sum_univ_three] <;> ring
  have hKK : K * K = (t ^ 2 + 8) • (T * T) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, T, mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Complex.real_smul] <;> ring
  have hK : K = T * T + (2 : ℝ) • Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, K, Q, Complex.real_smul] <;> ring
  have Hpos : H.PosSemidef := by
    have hPpos : P.PosSemidef := by simpa only [hP, hPP] using posSemidef_conjTranspose_mul_self P
    have hQpos : Q.PosSemidef := by simpa only [hQ, hQQ] using posSemidef_conjTranspose_mul_self Q
    have hTT : (T * T).PosSemidef := by simpa only [hT] using posSemidef_conjTranspose_mul_self T
    exact (hPpos.smul (by norm_num : 0 ≤ (2 : ℝ))).add
      ((hK ▸ hTT.add (hQpos.smul (by norm_num : 0 ≤ (2 : ℝ)))).smul (by positivity : 0 ≤ t/r))
  have hHS : H * H = S * S := by
    have coef : (t/r) * ((t/r) * (t ^ 2 + 8)) = t * t := by
      rw [← hr2]
      field_simp
    have splitCoef : t/r * (t/r * t ^ 2) + t/r * (t/r * 8) = t * t := by
      rw [← mul_add, ← mul_add, coef]
    simp only [H, S, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hPK, hKP, hPT, hTP, hPP, hKK, splitCoef, smul_zero, zero_add, add_zero]
  have hM : A + Complex.I • B = Uᴴ * S * Uᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, U, S, P, T, mul_apply, Fin.sum_univ_three, Complex.real_smul, Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq]
  have hAB : IsAbsoluteValue (A + Complex.I • B) AB := by
    refine ⟨Hpos.mul_mul_conjTranspose_same U, ?_⟩
    have conjugate (J : Mat) :
        (U * J * Uᴴ) * (U * J * Uᴴ) = U * (J * J) * Uᴴ := by
      simp only [mul_assoc]
      rw [← mul_assoc Uᴴ U, hU, one_mul]
    change (U * H * Uᴴ) * (U * H * Uᴴ) = _
    rw [conjugate, hHS, hM]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS, mul_assoc]
    rw [← mul_assoc U Uᴴ, hU', one_mul]
  have hdiag := Complex.nonneg_iff.mp ((h A B AA BB AB hA hB hAA hBB hAB).diag_nonneg (i := 2))
  have hd : 0 ≤ c * (t ^ 2 + (1 / b) * t ^ 2) - (t/r) * (4 + t ^ 2) := by
    have hh := hdiag.1
    simp [AA, BB, B, AB, U, H, P, K, mul_apply, Fin.sum_univ_three,
      Complex.real_smul, Complex.mul_re, pow_two] at hh
    rw [one_div]
    nlinarith only [hh]
  have hr3 : r ≤ 3 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hb1 : 1 ≤ b := by nlinarith [sq_nonneg t]
  have hterm : t < (t/r) * (4 + t ^ 2) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hr3 ht.le, mul_nonneg ht.le (sq_nonneg t)]
  have hinv : 1 / b ≤ 1 := (div_le_one hb).mpr hb1
  have hsum : c * (t ^ 2 + (1 / b) * t ^ 2) ≤ c * (2 * t ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith [mul_le_mul_of_nonneg_right hinv (sq_nonneg t)]
  have htprod : t * (1 + 4*c) = 1 := by dsimp [t]; field_simp
  have hct : 2 * c * t < 1 := by nlinarith
  have := mul_lt_mul_of_pos_right hct ht
  nlinarith
