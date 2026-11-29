import OMAStatements.S_mo_203146
import Mathlib

open OMA.S_mo_203146 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_203146.main := by
  classical
  intro n B p hb
  constructor
  · obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (energy B p) Finset.univ_nonempty
    exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩
  intro s hs
  let C := B⁻¹
  let v := p + signs s
  have hc : C.PosDef := hb.inv
  have hct : Cᵀ = C := isHermitian_iff_isSymm.mp hc.1
  have realSigns (i : Fin n) : Real.sign ((C *ᵥ v) i) = signs s i := by
    let a : ℝ := if s i then -2 else 2
    let z : Fin n → ℝ := Pi.single i a
    let t := Function.update s i (!(s i))
    have ht : p + signs t = v + z := by
      ext j
      by_cases h : j = i
      · subst j
        cases hi : s i <;> simp [v, z, a, t, signs, hi] <;> ring
      · simp [v, z, a, t, signs, h, Pi.single_eq_of_ne]
    have hz : z ≠ 0 := by
      intro h
      have he := congrFun h i
      cases hi : s i <;> norm_num [z, a, hi] at he
    have hp : 0 < z ⬝ᵥ (C *ᵥ z) := by simpa using hc.dotProduct_mulVec_pos hz
    have symmCross : v ⬝ᵥ (C *ᵥ z) = z ⬝ᵥ (C *ᵥ v) := by
      calc
        _ = (v ᵥ* C) ⬝ᵥ z := dotProduct_mulVec _ _ _
        _ = (C *ᵥ v) ⬝ᵥ z := by rw [← mulVec_transpose, hct]
        _ = _ := dotProduct_comm _ _
    have hh := hs t
    change (p + signs t) ⬝ᵥ (C *ᵥ (p + signs t)) ≤ v ⬝ᵥ (C *ᵥ v) at hh
    rw [ht, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, symmCross] at hh
    have hzv : z ⬝ᵥ (C *ᵥ v) < 0 := by linarith
    change Pi.single i a ⬝ᵥ (C *ᵥ v) < 0 at hzv
    rw [single_dotProduct] at hzv
    cases hi : s i with
    | false =>
      simp [a, hi] at hzv
      simpa [signs, hi] using Real.sign_of_neg (show (C *ᵥ v) i < 0 by linarith)
    | true =>
      simp [a, hi] at hzv
      simpa [signs, hi] using Real.sign_of_pos (show 0 < (C *ᵥ v) i by linarith)
  have hsign : (fun i => Real.sign (candidate B p s i)) = signs s := funext realSigns
  rw [hsign, candidate, mulVec_mulVec, B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit),
    one_mulVec]
