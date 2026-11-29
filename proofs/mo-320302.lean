import OMAStatements.S_mo_320302
import Mathlib

namespace OMA.P320302

open OMA.S_mo_320302

theorem aux_sq (u v : ℤ) (hu : 0 ≤ u) (hv : 1 ≤ v) : 1 ≤ u ^ 2 + v ^ 2 - u * v := by
  rcases eq_or_lt_of_le hu with h | h
  · subst h; nlinarith
  · nlinarith [sq_nonneg (u - v)]

/-- Lower bounds for a reduced form `a x^2 - 2 b x y + c y^2`. -/
theorem lb (a b c x y : ℤ) (R : Reduced a b c) :
    (y ≠ 0 → c ≤ a * x ^ 2 - 2 * b * x * y + c * y ^ 2) ∧
    (x ≠ 0 ∨ y ≠ 0 → a ≤ a * x ^ 2 - 2 * b * x * y + c * y ^ 2) := by
  obtain ⟨ha, hac, hb1, hb2, -⟩ := R
  have h2b : |2 * b| ≤ a := abs_le.mpr ⟨by linarith, hb2⟩
  have h1 : 2 * b * x * y ≤ a * |x| * |y| := by
    calc 2 * b * x * y ≤ |2 * b * x * y| := le_abs_self _
      _ = |2 * b| * |x| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ a * |x| * |y| := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right h2b (abs_nonneg _)
        · exact abs_nonneg _
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have key : ∀ u v : ℤ, 0 ≤ u → 1 ≤ v → a ≤ a * u ^ 2 - a * u * v + a * v ^ 2 := by
    intro u v hu hv
    have := aux_sq u v hu hv
    nlinarith
  constructor
  · intro hy
    have hv : 1 ≤ |y| := Int.one_le_abs hy
    have := key |x| |y| (abs_nonneg _) hv
    have hy1 : 1 ≤ y ^ 2 := by rw [hy2]; nlinarith
    nlinarith
  · intro hxy
    rcases hxy with hx | hy
    · have hu : 1 ≤ |x| := Int.one_le_abs hx
      have := key |y| |x| (abs_nonneg _) hu
      have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    · have hv : 1 ≤ |y| := Int.one_le_abs hy
      have := key |x| |y| (abs_nonneg _) hv
      have hy1 : 1 ≤ y ^ 2 := by rw [hy2]; nlinarith
      nlinarith

theorem core (a b c a' b' c' p q r s : ℤ) (hpos : 0 < a' * c' - b' ^ 2)
    (R : Reduced a b c) (R' : Reduced a' b' c')
    (e11 : p * b + q * a = b' * p - c' * r) (e21 : r * b + s * a = a' * p - b' * r)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    p * s - q * r = 1 ∧ a' ≤ a ∧ (r ≠ 0 → c' ≤ a) := by
  have hF : a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2 = (p * s - q * r) * a := by
    linear_combination (-p) * e21 + r * e11
  have ha := R.1
  have ha' := R'.1
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    rcases hdet with h' | h' <;> simp [h.1, h.2] at h'
  have hFpos : 0 < a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2 := by
    have hid : a' * (a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2)
        = (a' * p - b' * r) ^ 2 + (a' * c' - b' ^ 2) * r ^ 2 := by ring
    have : 0 < a' * (a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2) := by
      rw [hid]
      rcases hpr with hp | hr
      · by_cases hr : r = 0
        · subst hr
          have h0 : a' * p ≠ 0 := mul_ne_zero ha'.ne' hp
          have := lt_of_le_of_ne (sq_nonneg (a' * p)) (Ne.symm (pow_ne_zero 2 h0))
          nlinarith
        · have := pow_pos (abs_pos.mpr hr) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (a' * p - b' * r), mul_pos hpos this]
      · have := pow_pos (abs_pos.mpr hr) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (a' * p - b' * r), mul_pos hpos this]
    exact pos_of_mul_pos_right this ha'.le
  have hdet1 : p * s - q * r = 1 := by
    rcases hdet with h | h
    · exact h
    · rw [h] at hF; linarith
  refine ⟨hdet1, ?_, ?_⟩
  · have := (lb a' b' c' p r R').2 hpr
    rw [hF, hdet1, one_mul] at this
    exact this
  · intro hr
    have := (lb a' b' c' p r R').1 hr
    rw [hF, hdet1, one_mul] at this
    exact this

theorem solution_aux (d : ℤ) (hd : 1 ≤ d) (a b c a' b' c' : ℤ)
    (h1 : a * c - b ^ 2 = d) (h2 : a' * c' - b' ^ 2 = d)
    (R : Reduced a b c) (R' : Reduced a' b' c') (P : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hP : (P : Matrix (Fin 2) (Fin 2) ℤ) * mat a b c * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
        = mat a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  set Q : Matrix (Fin 2) (Fin 2) ℤ := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ) with hQ
  set N : Matrix (Fin 2) (Fin 2) ℤ := (P : Matrix (Fin 2) (Fin 2) ℤ) with hN
  have hQN : Q * N = 1 := by rw [hQ, hN, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one]
  have hPM : N * mat a b c = mat a' b' c' * N := by
    rw [← hP, Matrix.mul_assoc _ Q N, hQN, Matrix.mul_one]
  have hPM' : Q * mat a' b' c' = mat a b c * Q := by
    rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQN, Matrix.one_mul]
  have hdetN : N.det = 1 ∨ N.det = -1 :=
    Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det N).mp (Units.isUnit P))
  have hdetQ : Q.det = 1 ∨ Q.det = -1 :=
    Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det Q).mp (Units.isUnit P⁻¹))
  rw [Matrix.det_fin_two] at hdetN hdetQ
  have E := fun i j => congrFun (congrFun hPM i) j
  have E' := fun i j => congrFun (congrFun hPM' i) j
  have H := fun i j => congrFun (congrFun hQN i) j
  simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply] at E E' H
  have e11 := E 0 0
  have e21 := E 1 0
  have f11 := E' 0 0
  have f21 := E' 1 0
  have g10 := H 1 0
  have g11 := H 1 1
  simp at e11 e21 f11 f21 g10 g11
  have hpos : 0 < a' * c' - b' ^ 2 := by omega
  have hpos' : 0 < a * c - b ^ 2 := by omega
  obtain ⟨hd1, hle1, hc1⟩ := core a b c a' b' c' (N 0 0) (N 0 1) (N 1 0) (N 1 1) hpos R R'
    (by linear_combination e11) (by linear_combination e21) hdetN
  obtain ⟨-, hle2, hc2⟩ := core a' b' c' a b c (Q 0 0) (Q 0 1) (Q 1 0) (Q 1 1) hpos' R' R
    (by linear_combination f11) (by linear_combination f21) hdetQ
  have haa : a = a' := le_antisymm hle2 hle1
  subst haa
  have ha := R.1
  by_cases hr : N 1 0 = 0
  · rw [hr] at e11 hd1
    have hps : N 0 0 * N 1 1 = 1 := by linarith
    have hb : b' - b = N 0 0 * N 0 1 * a := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with h | h
      · rw [h] at e11 ⊢; linarith
      · rw [h] at e11 ⊢; linarith
    have hk : N 0 0 * N 0 1 = 0 := by
      set k := N 0 0 * N 0 1
      have h3 := R.2.2.1
      have h4 := R.2.2.2.1
      have h5 := R'.2.2.1
      have h6 := R'.2.2.2.1
      by_contra hk
      rcases lt_or_gt_of_ne hk with h | h
      · have : k * a ≤ -a := by nlinarith
        linarith
      · have : a ≤ k * a := by nlinarith
        linarith
    rw [hk, zero_mul] at hb
    have hbb : b = b' := by linarith
    subst hbb
    refine ⟨rfl, rfl, ?_⟩
    have : a * c = a * c' := by linarith
    exact mul_left_cancel₀ ha.ne' this
  · have hc' := hc1 hr
    have hr2 : Q 1 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at g10
      rw [h0, zero_mul, zero_add] at g11
      have : Q 1 1 = 0 := by
        rcases mul_eq_zero.mp g10 with h | h
        · exact h
        · exact absurd h hr
      rw [this, zero_mul] at g11
      exact zero_ne_one g11
    have hc := hc2 hr2
    have hcc : c = a := le_antisymm hc R.2.1
    have hcc' : c' = a := le_antisymm hc' R'.2.1
    subst hcc hcc'
    have hb0 := R.2.2.2.2 rfl
    have hb0' := R'.2.2.2.2 rfl
    have hsq : b ^ 2 = b' ^ 2 := by linarith
    have : b = b' := by nlinarith [sq_nonneg (b - b'), sq_nonneg (b + b')]
    exact ⟨rfl, this, rfl⟩

end OMA.P320302

theorem OMA.solution : type_of% @OMA.S_mo_320302.main := by
  intro d hd a b c a' b' c' h1 h2 R R' ⟨P, hP⟩
  exact OMA.P320302.solution_aux d hd a b c a' b' c' h1 h2 R R' P hP
