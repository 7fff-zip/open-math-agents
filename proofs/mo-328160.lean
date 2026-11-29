import OMAStatements.S_mo_328160
import Mathlib

namespace OMA.P_mo_328160

open Polynomial OMA.S_mo_328160

section General

variable {F : Type*} [Field F]

lemma sq_form (r : F) : (X - C r) ^ 2 = X ^ 2 - C (2 * r) * X + C (r ^ 2) := by
  simp only [map_mul, map_pow, map_ofNat]
  ring

lemma quad_eq_iff (a b t d : F) :
    (X ^ 2 - C a * X + C b : F[X]) = X ^ 2 - C t * X + C d ↔ a = t ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    simp [coeff_X, coeff_C] at h1 h0
    exact ⟨h1, h0⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma charpoly_eq_sq_iff (A : Matrix (Fin 2) (Fin 2) F) (r : F) :
    A.charpoly = (X - C r) ^ 2 ↔ 2 * r = A.trace ∧ r ^ 2 = A.det := by
  rw [Matrix.charpoly_fin_two, sq_form, eq_comm, quad_eq_iff]

lemma squarefree_iff (A : Matrix (Fin 2) (Fin 2) F) :
    Squarefree A.charpoly ↔ ∀ r : F, ¬ (2 * r = A.trace ∧ r ^ 2 = A.det) := by
  constructor
  · intro h r hr
    have e : A.charpoly = (X - C r) ^ 2 := (charpoly_eq_sq_iff A r).2 hr
    have hu := h (X - C r) (by rw [e, sq])
    exact not_isUnit_X_sub_C r hu
  · intro h x hx
    have hmon := Matrix.charpoly_monic A
    have hdeg : A.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    have hne : A.charpoly ≠ 0 := hmon.ne_zero
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      exact hne hx
    have hle := natDegree_le_of_dvd hx hne
    rw [natDegree_mul hx0 hx0, hdeg] at hle
    by_cases h0 : x.natDegree = 0
    · rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hx0, h0]
      rfl
    · exfalso
      have h1 : x.natDegree = 1 := by omega
      have hd1 : x.degree = 1 := by rw [degree_eq_natDegree hx0, h1]; rfl
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hd1
      have hdx : X - C r ∣ x := dvd_iff_isRoot.2 hr
      have hsq : (X - C r) ^ 2 ∣ A.charpoly := by
        rw [sq]; exact dvd_trans (mul_dvd_mul hdx hdx) hx
      have e := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C r).pow 2) hmon hsq
        (by rw [hdeg, natDegree_pow, natDegree_X_sub_C])
      exact h r ((charpoly_eq_sq_iff A r).1 e)

lemma minpoly_eq (A : Matrix (Fin 2) (Fin 2) F) (h : Squarefree A.charpoly) :
    minpoly F A = A.charpoly := by
  have hd := Matrix.minpoly_dvd_charpoly A
  have hint : IsIntegral F A := Matrix.isIntegral A
  have hm := minpoly.monic hint
  have hmon := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hle := natDegree_le_of_dvd hd hmon.ne_zero
  have hpos := minpoly.natDegree_pos hint
  rw [hdeg] at hle
  by_cases h2 : (minpoly F A).natDegree = 2
  · exact (eq_of_monic_of_dvd_of_natDegree_le hm hmon hd (by rw [hdeg, h2])).symm
  · exfalso
    have h1 : (minpoly F A).natDegree = 1 := by omega
    have e := hm.eq_X_add_C h1
    have ha := minpoly.aeval F A
    rw [e] at ha
    simp only [map_add, aeval_X, aeval_C] at ha
    set c := (minpoly F A).coeff 0
    have ent : ∀ i j, A i j + (algebraMap F (Matrix (Fin 2) (Fin 2) F) c) i j = 0 := by
      intro i j
      have := congrFun (congrFun ha i) j
      simpa using this
    have e00 := ent 0 0
    have e01 := ent 0 1
    have e10 := ent 1 0
    have e11 := ent 1 1
    simp [Matrix.algebraMap_matrix_apply] at e00 e01 e10 e11
    apply (squarefree_iff A).1 h (-c)
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    have a00 : A 0 0 = -c := by linear_combination e00
    have a11 : A 1 1 = -c := by linear_combination e11
    rw [a00, a11, e01, e10]
    constructor <;> ring

lemma isRegularSemisimple_iff (A : Matrix (Fin 2) (Fin 2) F) :
    IsRegularSemisimple A ↔
      ∀ r : F, ¬ (2 * r = A 0 0 + A 1 1 ∧ r ^ 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [← Matrix.trace_fin_two, ← Matrix.det_fin_two, ← squarefree_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, minpoly_eq A h⟩⟩

/-- The predicate counted, on the four entries `(a, b, c, d)` of `!![a, b; c, d]`. -/
abbrev good (x : F × F × F × F) : Prop :=
  x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧
    ∀ r : F, ¬ (2 * r = x.1 + x.2.2.2 ∧ r ^ 2 = x.1 * x.2.2.2 - x.2.1 * x.2.2.1)

/-- Regular semisimple elements of `SL(2, F)` correspond to quadruples satisfying `good`. -/
def equivGood :
    {A : Matrix.SpecialLinearGroup (Fin 2) F //
      IsRegularSemisimple (A : Matrix (Fin 2) (Fin 2) F)} ≃ {x : F × F × F × F // good x} where
  toFun A := ⟨((A.1 : Matrix (Fin 2) (Fin 2) F) 0 0, (A.1 : Matrix (Fin 2) (Fin 2) F) 0 1,
      (A.1 : Matrix (Fin 2) (Fin 2) F) 1 0, (A.1 : Matrix (Fin 2) (Fin 2) F) 1 1), by
    refine ⟨?_, ?_⟩
    · have := A.1.2
      rw [Matrix.det_fin_two] at this
      exact this
    · exact (isRegularSemisimple_iff _).1 A.2⟩
  invFun x := ⟨⟨!![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2], by
      rw [Matrix.det_fin_two_of]; exact x.2.1⟩, by
    rw [isRegularSemisimple_iff]
    simpa using x.2.2⟩
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv x := rfl

lemma numRegSS_two [Fintype F] [DecidableEq F] :
    numRegSS 2 F = (Finset.univ.filter (fun x : F × F × F × F => good x)).card := by
  unfold numRegSS
  rw [Nat.card_congr equivGood, Nat.card_eq_fintype_card, Fintype.card_subtype]

end General

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma c2 : (Finset.univ.filter (fun x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 => good x)).card = 2 := by
  unfold good; decide +kernel

lemma c3 : (Finset.univ.filter (fun x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 => good x)).card = 6 := by
  unfold good; decide +kernel

lemma c5 : (Finset.univ.filter (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 => good x)).card = 70 := by
  unfold good; decide +kernel

set_option maxRecDepth 100000 in
lemma c7 : (Finset.univ.filter (fun x : ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 => good x)).card =
    238 := by
  unfold good; decide +kernel

lemma eval_cubic (P : ℚ[X]) (hm : P.Monic) (hd : P.natDegree = 3) (x : ℚ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + x ^ 3 := by
  have h3 : P.coeff 3 = 1 := by
    have := hm.leadingCoeff
    rw [leadingCoeff, hd] at this
    exact this
  rw [eval_eq_sum_range, hd]
  simp [Finset.sum_range_succ, h3]

end OMA.P_mo_328160

open OMA.P_mo_328160 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328160.main) := by
  intro h
  obtain ⟨P, hm, hd, hP⟩ := h 2 (by norm_num)
  norm_num at hd
  have h2 := hP (ZMod 2)
  have h3 := hP (ZMod 3)
  have h5 := hP (ZMod 5)
  have h7 := hP (ZMod 7)
  rw [numRegSS_two, c2, ZMod.card, eval_cubic P hm hd] at h2
  rw [numRegSS_two, c3, ZMod.card, eval_cubic P hm hd] at h3
  rw [numRegSS_two, c5, ZMod.card, eval_cubic P hm hd] at h5
  rw [numRegSS_two, c7, ZMod.card, eval_cubic P hm hd] at h7
  push_cast at h2 h3 h5 h7
  linarith
