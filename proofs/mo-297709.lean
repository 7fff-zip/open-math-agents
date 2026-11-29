import OMAStatements.S_mo_297709
import Mathlib

open Set Matrix
open scoped ComplexOrder

open OMA.S_mo_297709

private noncomputable def al : Fin 2 → ℂ :=
  fun i => (↑(if i = 0 then (1 : ℝ) else 1/2) : ℂ)

private theorem ad (i : Fin 2) : star (al i) = al i := by
  simp [al]

private noncomputable def ae : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec al (star al)

private noncomputable def an : Fin 2 → ℂ :=
  fun i => if i = 0 then -1/2 else 1

private theorem ac : ae *ᵥ an = 0 := by
  rw [ae,vecMulVec_mulVec]
  have hZero : star al ⬝ᵥ an = 0 := by
    norm_num [dotProduct,Fin.sum_univ_two,Pi.star_apply,ad,al,an]
  simp [hZero]

private theorem ah : ae 0 0 = 1 := by
  norm_num [ae,vecMulVec_apply,Pi.star_apply,ad,al]

private theorem ai : ae 0 1 = 1/2 := by
  norm_num [ae,vecMulVec_apply,Pi.star_apply,ad,al]

private theorem aj : ae 1 0 = 1/2 := by
  norm_num [ae,vecMulVec_apply,Pi.star_apply,ad,al]

private theorem ak : ae 1 1 = 1/4 := by
  norm_num [ae,vecMulVec_apply,Pi.star_apply,ad,al]

private noncomputable def am (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  star an ⬝ᵥ (A *ᵥ an)

private theorem aa (t s : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    am (t • A + s • B) = t • am A + s • am B := by
  simp only [am,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]

private theorem ag {x y t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hTotal : t+s=1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hMix : t*x+s*y=1) : x=1 := by
  have hX : 0 ≤ t*(1-x) := mul_nonneg ht.le (sub_nonneg.mpr hx)
  have hY : 0 ≤ s*(1-y) := mul_nonneg hs.le (sub_nonneg.mpr hy)
  have hz : t*(1-x) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')).symm

private theorem ab (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef)
    (hK : A *ᵥ an = 0) (h00 : A 0 0 = 1) : A = ae := by
  have eqRow (i : Fin 2) : A i 0 * (-1/2) + A i 1 = 0 := by
    have he := congrFun hK i
    simpa [mulVec,dotProduct,Fin.sum_univ_two,an] using he
  have h01 : A 0 1 = 1/2 := by
    have he := eqRow 0
    rw [h00] at he
    linear_combination he
  have hHerm : star (A 1 0) = A 0 1 := by
    exact congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1) hA.isHermitian
  have h10 : A 1 0 = 1/2 := by
    rw [h01] at hHerm
    simpa [Complex.star_def] using congrArg star hHerm
  have h11 : A 1 1 = 1/4 := by
    have he := eqRow 1
    rw [h10] at he
    linear_combination he
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00.trans ah.symm
  · exact h01.trans ai.symm
  · exact h10.trans aj.symm
  · exact h11.trans ak.symm

private theorem af : ae ∈ (BoundedDiagonalPSD 2).extremePoints ℝ := by
  constructor
  · refine ⟨posSemidef_vecMulVec_self_star al,?_⟩
    intro i
    fin_cases i
    · change (ae 0 0).re ≤ 1
      rw [ah]
      norm_num
    · change (ae 1 1).re ≤ 1
      rw [ak]
      norm_num [Complex.div_re]
  · intro A hA B hB hSeg
    obtain ⟨t,s,ht,hs,hSum,hmix⟩ := hSeg
    have hA0 : 0 ≤ am A := hA.1.dotProduct_mulVec_nonneg an
    have hB0 : 0 ≤ am B := hB.1.dotProduct_mulVec_nonneg an
    have hZ : am ae = 0 := by
      simp only [am,ac,dotProduct_zero]
    have hQ := congrArg am hmix
    rw [aa,hZ] at hQ
    have hR := congrArg Complex.re hQ
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.zero_re] at hR
    have hAr := (Complex.nonneg_iff.mp hA0).1
    have hBr := (Complex.nonneg_iff.mp hB0).1
    have hRa : t*(am A).re = 0 := by
      linarith [mul_nonneg ht.le hAr,mul_nonneg hs.le hBr]
    have hAc : am A = 0 := Complex.ext
      ((mul_eq_zero.mp hRa).resolve_left ht.ne') (Complex.nonneg_iff.mp hA0).2.symm
    have hK : A *ᵥ an = 0 := (hA.1.dotProduct_mulVec_zero_iff an).mp hAc
    have hD := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => (T 0 0).re) hmix
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,
      ah,Complex.one_re] at hD
    have hDiag := ag ht hs hSum (hA.2 0) (hB.2 0) hD
    have hDiagIm := (Complex.nonneg_iff.mp (hA.1.diag_nonneg (i := 0))).2.symm
    exact ab A hA.1 hK (Complex.ext hDiag hDiagIm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297709.main) := by
  intro h
  have hNe : ae ≠ 0 := by
    intro he
    have h00 : ae 0 0 = 0 :=
      congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 0) he
    rw [ah] at h00
    exact one_ne_zero h00
  have hVal := h 2 ae hNe af 1
  rw [ak] at hVal
  norm_num at hVal
