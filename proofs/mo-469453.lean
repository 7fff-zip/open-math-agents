import OMAStatements.S_mo_469453
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
A four-dimensional counterexample. Let A=diag(0,1,-1,i), let U be the real
Sylvester Hadamard matrix divided by 2, and let B=UAU. Both matrices are normal
and their common spectrum is {0,1,-1,i}. The two commutator determinants are
-1 and 0, respectively, so their ranks differ.

The question was previously answered negatively by Jordan Payette (2024) in
the linked cross-post, using a different explicit real-matrix counterexample:
https://math.stackexchange.com/a/4902130
This proof verifies the Hadamard-conjugate witness against the full source.
-/

namespace OMA.S_mo_469453

open scoped Matrix

private noncomputable def al : Fin 4 → ℂ := ![0, 1, -1, Complex.I]

private noncomputable def av : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal al

private noncomputable def ax : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

private noncomputable def aw : Matrix (Fin 4) (Fin 4) ℂ :=
  ax * av * ax

private theorem ao : ax * ax = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ax, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem aj : axᴴ = ax := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ax, Matrix.conjTranspose_apply, map_ofNat]

private theorem am : IsStarNormal av := by
  refine ⟨?_⟩
  change avᴴ * av = av * avᴴ
  simp [av, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm]

private theorem ar (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    (ax * X * ax) * (ax * Y * ax) = ax * (X * Y) * ax := by
  have hu (Z : Matrix (Fin 4) (Fin 4) ℂ) : ax * (ax * Z) = Z := by
    rw [← mul_assoc, ao, one_mul]
  simp only [mul_assoc, hu]

private theorem an : IsStarNormal aw := by
  refine ⟨?_⟩
  change awᴴ * aw = aw * awᴴ
  have hb : awᴴ = ax * avᴴ * ax := by
    simp only [aw, Matrix.conjTranspose_mul, aj, mul_assoc]
  rw [hb, aw, ar, ar]
  exact congrArg (fun X => ax * X * ax) am.star_comm_self.eq

private noncomputable def ay : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨ax, ax, ao, ao⟩

private theorem ai : spectrum ℂ aw = spectrum ℂ av := by
  exact spectrum.units_conjugate (u := ay)

private theorem ag :
    ∀ z ∈ spectrum ℂ av, z.im = 0 ∨ ‖z‖ = 1 := by
  intro z hz
  rw [av, spectrum_diagonal] at hz
  obtain ⟨i, rfl⟩ := hz
  fin_cases i <;> simp [al]

private theorem ah :
    ∀ z ∈ spectrum ℂ aw, z.im = 0 ∨ ‖z‖ = 1 := by
  rw [ai]
  exact ag


private theorem au : aw =
    !![Complex.I/4, -1/2-Complex.I/4, 1/2-Complex.I/4, Complex.I/4;
       -1/2-Complex.I/4, Complex.I/4, Complex.I/4, 1/2-Complex.I/4;
       1/2-Complex.I/4, Complex.I/4, Complex.I/4, -1/2-Complex.I/4;
       Complex.I/4, 1/2-Complex.I/4, -1/2-Complex.I/4, Complex.I/4] := by
  ext i j
  change ((ax * Matrix.diagonal al) * ax) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [ax, al,
      Fin.sum_univ_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]

private theorem aq : av * aw - aw * av =
    !![0, 1/2+Complex.I/4, 1/2-Complex.I/4, 1/4;
       -1/2-Complex.I/4, 0, Complex.I/2, 1/4-3*Complex.I/4;
       -1/2+Complex.I/4, -Complex.I/2, 0, 1/4+3*Complex.I/4;
       -1/4, -1/4+3*Complex.I/4, -1/4-3*Complex.I/4, 0] := by
  rw [au]
  ext i j
  simp only [Matrix.sub_apply, av, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [al, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]

private theorem ae : avᴴ * aw - aw * avᴴ =
    !![0, 1/2+Complex.I/4, 1/2-Complex.I/4, -1/4;
       -1/2-Complex.I/4, 0, Complex.I/2, 3/4+Complex.I/4;
       -1/2+Complex.I/4, -Complex.I/2, 0, 3/4-Complex.I/4;
       1/4, -3/4-Complex.I/4, -3/4+Complex.I/4, 0] := by
  rw [au]
  ext i j
  simp only [Matrix.sub_apply, av, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [al, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Matrix.conjTranspose_apply]

private theorem ap (i : Fin 4) (j : Fin 3) :
    i.succAbove j =
      (!![1, 2, 3; 0, 2, 3; 0, 1, 3; 0, 1, 2] : Matrix (Fin 4) (Fin 3) (Fin 4)) i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ak : (av * aw - aw * av).det = -1 := by
  rw [aq, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, ap]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.succ, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem ad : (avᴴ * aw - aw * avᴴ).det = 0 := by
  rw [ae, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, ap]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.succ, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem ab {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.rank = Fintype.card ι) : A.det ≠ 0 := by
  have hlin : LinearIndependent ℂ A.col := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    simpa only [Set.finrank, ← A.rank_eq_finrank_span_cols] using h.symm
  exact ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hlin)).ne_zero

private theorem af {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.det = 0) : A.rank < Fintype.card ι := by
  have hle := A.rank_le_card_width
  have hne : A.rank ≠ Fintype.card ι := by
    intro heq
    exact ab A heq h
  exact lt_of_le_of_ne hle hne

private theorem aa
    (C D : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.det = -1) (hD : D.det = 0) :
    D.rank < C.rank := by
  have hc : C.rank = 4 := by
    simpa only [Fintype.card_fin] using
      Matrix.rank_of_det_ne_zero (A := C) (by rw [hC]; exact neg_ne_zero.mpr one_ne_zero)
  rw [hc]
  simpa only [Fintype.card_fin] using af D hD

private theorem ac :
    (avᴴ * aw - aw * avᴴ).rank <
      (av * aw - aw * av).rank :=
  aa _ _ ak ad


end OMA.S_mo_469453

open OMA.S_mo_469453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469453.main) := by
  intro h
  exact (ne_of_gt ac)
    (h 4 av aw am an ag ah)
