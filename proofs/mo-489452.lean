import OMAStatements.S_mo_489452
import Mathlib

/-!
The example is the two-dimensional range of an injective linear map into a finite
complex ℓ¹⁰ space. Six equally spaced phases and positive quadrature weights realize
a perturbation of the Euclidean tenth power. The perturbation is odd on orthogonal
equal-length pairs and has a nonzero higher harmonic on every phase circle.
Compactness turns these facts into a strict uniform bound below √2.
-/

open Polynomial
open scoped InnerProductSpace

namespace MO489452

abbrev E := EuclideanSpace ℂ (Fin 2)

noncomputable def perturbation (z : E) : ℝ :=
  (‖z‖ ^ 2) ^ 2 * (‖z 0‖ ^ 2 - ‖z 1‖ ^ 2) ^ 3 +
    (2 * (z 0 * star (z 1)).re) ^ 5

private lemma coord_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_coord_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, coord_sq]

private lemma star_mul_complex (a b : ℂ) : star (a * b) = star a * star b := by
  simp only [star_mul, mul_comm (star b) (star a)]

private lemma coord_inner (u v : E) :
    ⟪u, v⟫_ℂ = v 0 * star (u 0) + v 1 * star (u 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rfl

private lemma coord_norm (u : E) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma coord_rows (u v : E) (hn : ‖u‖ = ‖v‖) (hi : ⟪u, v⟫_ℂ = 0) :
    ‖u 0‖ ^ 2 + ‖v 0‖ ^ 2 = ‖u‖ ^ 2 ∧
      ‖u 1‖ ^ 2 + ‖v 1‖ ^ 2 = ‖u‖ ^ 2 ∧
      u 0 * star (u 1) + v 0 * star (v 1) = 0 := by
  by_cases hu : u = 0
  · have hv : v = 0 := norm_eq_zero.mp (by simpa [hu] using hn.symm)
    simp [hu, hv]
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Fin.cases (u i) (fun _ => v i) j
  have hij : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mp hi
  have hcol : star M * M = (‖u‖ : ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change star (u 0) * u 0 + star (u 1) * u 1 =
        (‖u‖ : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      rw [Matrix.one_apply_eq, mul_one, mul_comm (star (u 0)), mul_comm (star (u 1)),
        ← coord_inner, inner_self_eq_norm_sq_to_K]
      rfl
    · change star (u 0) * v 0 + star (u 1) * v 1 =
        (‖u‖ : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
      rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero,
        mul_comm (star (u 0)), mul_comm (star (u 1)), ← coord_inner, hi]
    · change star (v 0) * u 0 + star (v 1) * u 1 =
        (‖u‖ : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
      rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero,
        mul_comm (star (v 0)), mul_comm (star (v 1)), ← coord_inner, hij]
    · change star (v 0) * v 0 + star (v 1) * v 1 =
        (‖u‖ : ℂ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      rw [Matrix.one_apply_eq, mul_one, mul_comm (star (v 0)), mul_comm (star (v 1)),
        ← coord_inner, inner_self_eq_norm_sq_to_K, ← hn]
      rfl
  let s : ℂ := (‖u‖ : ℂ) ^ 2
  have hs : s ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  have hleft : (s⁻¹ • star M) * M = 1 := by
    rw [Matrix.smul_mul, hcol]
    change s⁻¹ • (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hright : M * (s⁻¹ • star M) = 1 := mul_eq_one_comm.mp hleft
  have hrow : M * star M = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_smul] at hright
    rw [← hright, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have rows (i j : Fin 2) :
      u i * star (u j) + v i * star (v j) = s * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    have h : (M * star M) i j = (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j :=
      congrFun (congrFun hrow i) j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.smul_apply] at h
    simp only [Matrix.conjTranspose_apply, smul_eq_mul, Fin.sum_univ_two] at h
    exact h
  have diag (i : Fin 2) : ‖u i‖ ^ 2 + ‖v i‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := rows i i
    rw [coord_sq, coord_sq, Matrix.one_apply_eq, mul_one, ← Complex.ofReal_add] at h
    dsimp only [s] at h
    exact_mod_cast h
  refine ⟨diag 0, diag 1, ?_⟩
  simpa only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero] using rows 0 1

theorem perturbation_odd (u v : E) (hn : ‖u‖ = ‖v‖) (hi : ⟪u, v⟫_ℂ = 0) :
    perturbation u + perturbation v = 0 := by
  obtain ⟨h0, h1, h01⟩ := coord_rows u v hn hi
  have ha : ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 = -(‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) := by linarith
  have hb : 2 * (v 0 * star (v 1)).re = -(2 * (u 0 * star (u 1)).re) := by
    have h := congrArg Complex.re h01
    simp only [Complex.add_re, Complex.zero_re] at h
    linarith
  unfold perturbation
  rw [← hn, ha, hb]
  ring

private lemma phase_poly_ne (a b c : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    let q (z : ℂ) : ℂ[X] := C z * X ^ 2 + C (star z)
    C 8 * X ^ 2 * q a ^ 3 + C 2 * q b ^ 5 -
      (C c * X ^ 6 + C (star c) * X ^ 4) ≠ 0 := by
  dsimp only
  let q (z : ℂ) : ℂ[X] := C z * X ^ 2 + C (star z)
  let A : ℂ[X] := C 8 * X ^ 2 * q a ^ 3
  let B : ℂ[X] := C 2 * q b ^ 5
  let T : ℂ[X] := C c * X ^ 6 + C (star c) * X ^ 4
  change A + B - T ≠ 0
  have hq (z : ℂ) : (q z).natDegree ≤ 2 := by
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (by simp)
  have hq_eq {z : ℂ} (hz : z ≠ 0) : (q z).natDegree = 2 := by
    unfold q
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow _ _ hz
    · rw [natDegree_C, natDegree_C_mul_X_pow _ _ hz]
      decide
  have hA : A.natDegree ≤ 8 := by
    calc
      A.natDegree ≤ (C (8 : ℂ) * X ^ 2).natDegree + (q a ^ 3).natDegree :=
        natDegree_mul_le
      _ ≤ 2 + 3 * 2 := by
        rw [natDegree_pow]
        gcongr
        · exact natDegree_C_mul_X_pow_le _ _
        · exact hq a
      _ = 8 := rfl
  have hT : T.natDegree ≤ 6 := by
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _)
      ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
  intro h
  have hsum : A + B = T := sub_eq_zero.mp h
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    have hB : B = 0 := by simp [B, q, hb]
    have hqa : q a ≠ 0 := by
      intro hqa
      have h := hq_eq ha
      rw [hqa] at h
      simp at h
    have hAeq : A.natDegree = 8 := by
      unfold A
      rw [natDegree_mul (by simp) (pow_ne_zero _ hqa),
        natDegree_C_mul_X_pow _ _ (by norm_num), natDegree_pow, hq_eq ha]
    rw [hB, add_zero] at hsum
    rw [hsum] at hAeq
    omega
  · have hBeq : B.natDegree = 10 := by
      unfold B
      rw [natDegree_C_mul (by norm_num), natDegree_pow, hq_eq hb]
    have hleft : (A + B).natDegree = 10 := by
      rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by omega), hBeq]
    rw [hsum] at hleft
    omega

private lemma phase_norm_infinite : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  have h : Set.InjOn (circleMap 0 1) (Set.Ioc (0 : ℝ) 1) := by
    rw [← Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by
      rw [zero_sub, abs_neg, abs_one]
      linarith [Real.pi_gt_three])
  apply (Set.Ioc_infinite (show (0 : ℝ) < 1 by norm_num)).image h |>.mono
  rintro _ ⟨t, _, rfl⟩
  simp [norm_circleMap_zero]

private lemma coord_pair_expand (a b c d α : ℂ) (hα : α * star α = 1) :
    (a + α * b) * star (c + α * d) =
      a * star c + b * star d + α * (b * star c) + star α * (a * star d) := by
  rw [star_add, star_mul_complex]
  linear_combination (b * star d) * hα

theorem perturbation_nonlinear (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 0) (c : ℂ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ perturbation (x + α • y) ≠ (α*c).re := by
  let a := y 0 * star (x 0) - y 1 * star (x 1)
  let b := y 0 * star (x 1) + y 1 * star (x 0)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hab
    push Not at hab
    obtain ⟨ha, hb⟩ := hab
    have hi : y 0 * star (x 0) + y 1 * star (x 1) = 0 := by
      simpa only [coord_inner] using hxy
    have hprod0 : y 0 * star (x 0) = 0 := by
      change y 0 * star (x 0) - y 1 * star (x 1) = 0 at ha
      linear_combination (hi + ha) / 2
    have hprod1 : y 1 * star (x 1) = 0 := by
      change y 0 * star (x 0) - y 1 * star (x 1) = 0 at ha
      linear_combination (hi - ha) / 2
    have hy0 : y 0 = 0 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro hx1
          simpa [hx, hx0, hx1] using coord_norm x
        have hb' : y 0 * star (x 1) = 0 := by simpa [b, hx0] using hb
        exact (mul_eq_zero.mp hb').resolve_right (by simpa using hx1)
      · exact (mul_eq_zero.mp hprod0).resolve_right (by simpa using hx0)
    have hy1 : y 1 = 0 := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro hx0
          simpa [hx, hx0, hx1] using coord_norm x
        have hb' : y 1 * star (x 0) = 0 := by simpa [b, hy0] using hb
        exact (mul_eq_zero.mp hb').resolve_right (by simpa using hx0)
      · exact (mul_eq_zero.mp hprod1).resolve_right (by simpa using hx1)
    simpa [hy, hy0, hy1] using coord_norm y
  let q (z : ℂ) : ℂ[X] := C z * X ^ 2 + C (star z)
  let p : ℂ[X] := C 8 * X ^ 2 * q a ^ 3 + C 2 * q b ^ 5 -
    (C c * X ^ 6 + C (star c) * X ^ 4)
  have hp : p ≠ 0 := phase_poly_ne a b c hab
  by_contra h
  have hlin (α : ℂ) (hα : ‖α‖ = 1) : perturbation (x + α • y) = (α*c).re := by
    by_contra hne
    exact h ⟨α, hα, hne⟩
  apply hp
  apply eq_zero_of_infinite_isRoot
  apply phase_norm_infinite.mono
  intro α hα
  change ‖α‖ = 1 at hα
  change p.eval α = 0
  have hα' : α * star α = 1 := by rw [coord_sq, hα]; norm_num
  obtain ⟨h0, h1, h01⟩ := coord_rows x y (hx.trans hy.symm) hxy
  have const0 : x 0 * star (x 0) + y 0 * star (y 0) = 1 := by
    rw [coord_sq, coord_sq, ← Complex.ofReal_add, h0, hx]
    norm_num
  have const1 : x 1 * star (x 1) + y 1 * star (y 1) = 1 := by
    rw [coord_sq, coord_sq, ← Complex.ofReal_add, h1, hx]
    norm_num
  have hz (i : Fin 2) : (x + α • y) i = x i + α * y i := rfl
  have ha' :
      ((‖(x + α • y) 0‖ ^ 2 - ‖(x + α • y) 1‖ ^ 2 : ℝ) : ℂ) =
        α * a + star (α * a) := by
    rw [Complex.ofReal_sub, ← coord_sq, ← coord_sq, hz, hz,
      coord_pair_expand _ _ _ _ α hα', coord_pair_expand _ _ _ _ α hα']
    dsimp only [a]
    simp only [star_mul_complex, star_sub, star_star]
    linear_combination const0 - const1
  let z := x + α • y
  have hb' : ((2 * (z 0 * star (z 1)).re : ℝ) : ℂ) = α * b + star (α * b) := by
    rw [← Complex.add_conj, ← Complex.star_def]
    dsimp only [z, b]
    simp only [star_mul_complex, star_add, star_star]
    rw [mul_comm (star ((x + α • y) 0)) ((x + α • y) 1)]
    rw [hz, hz, coord_pair_expand _ _ _ _ α hα', coord_pair_expand _ _ _ _ α hα']
    have h10 : x 1 * star (x 0) + y 1 * star (y 0) = 0 := by
      simpa only [star_add, star_mul_complex, star_star, star_zero,
        mul_comm (star (x 0)), mul_comm (star (y 0))] using congrArg star h01
    linear_combination h01 + h10
  have hnorm : ‖z‖ ^ 2 = 2 := by
    have hi : ⟪x, α • y⟫_ℂ = 0 := by rw [inner_smul_right, hxy, mul_zero]
    dsimp [z]
    rw [pow_two]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (α • y) hi,
      norm_smul, hx, hy, hα]
    norm_num
  have hpR := hlin α hα
  change perturbation z = _ at hpR
  unfold perturbation at hpR
  rw [hnorm] at hpR
  have hpC : (2:ℂ) ^ 2 *
      ((‖(x + α • y) 0‖ ^ 2 - ‖(x + α • y) 1‖ ^ 2 : ℝ) : ℂ)^3 +
      ((2 * (z 0 * star (z 1)).re : ℝ) : ℂ)^5 = ((α*c).re : ℂ) := by
    exact_mod_cast hpR
  rw [ha', hb'] at hpC
  have factor (d : ℂ) : d * α ^ 2 + star d = α * (α*d + star (α*d)) := by
    rw [star_mul_complex]
    linear_combination -(star d) * hα'
  have hphase :
      c * α ^ 6 + star c * α ^ 4 = α ^ 5 * ((2 * (α*c).re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, ← Complex.star_def, star_mul_complex]
    linear_combination -(star c * α^4) * hα'
  simp only [p, q, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [factor a, factor b, hphase, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination 2 * α ^ 5 * hpC

end MO489452

namespace MO489452

open scoped BigOperators ENNReal
open Complex Finset

noncomputable section

private def sixPhases : Fin 6 → ℂ :=
  ![1, -1, (1 + (Real.sqrt 3 : ℂ) * I) / 2, -(1 + (Real.sqrt 3 : ℂ) * I) / 2,
    (-1 + (Real.sqrt 3 : ℂ) * I) / 2, -(-1 + (Real.sqrt 3 : ℂ) * I) / 2]

private def momentPolynomial (u v : ℝ) : ℝ :=
  v^5 + 25*u*v^4 + 100*u^2*v^3 + 100*u^3*v^2 + 25*u^4*v + u^5

private lemma complexPowTen (z : ℂ) : ‖z‖ ^ (10 : ℕ) = normSq z ^ 5 := by
  rw [← Complex.sq_norm, ← pow_mul]

private lemma sixPhases_norm (j : Fin 6) : normSq (sixPhases j) = 1 := by
  fin_cases j <;>
    norm_num [sixPhases, normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im]

private lemma sixPhaseAverage (u v : ℂ) :
    (∑ j : Fin 6, ‖u + sixPhases j * v‖ ^ (10 : ℕ)) / 6 =
      momentPolynomial (normSq u) (normSq v) := by
  let S := normSq u + normSq v
  let d := v * star u
  let A := d.re
  let B := d.im
  let T := A^2 + B^2
  let h := Real.sqrt 3
  have hs : h^2 = 3 := Real.sq_sqrt (by norm_num)
  have step (j : Fin 6) :
      normSq (u + sixPhases j * v) = S + 2 * (sixPhases j * d).re := by
    rw [add_comm, normSq_add, normSq_mul, sixPhases_norm, one_mul]
    simp only [S, d, mul_assoc, star_def]
    ring
  have moment2 : (2*A)^2 + (A-h*B)^2 + (-A-h*B)^2 = 6*T := by
    dsimp [T]
    linear_combination (2*B^2)*hs
  have moment4 : (2*A)^4 + (A-h*B)^4 + (-A-h*B)^4 = 18*T^2 := by
    dsimp [T]
    linear_combination (12*A^2*B^2 + 2*(h^2+3)*B^4)*hs
  have hT : T = normSq u * normSq v := by
    calc
      T = normSq d := by simp only [T, A, B, normSq_apply, pow_two]
      _ = _ := by simp [d, normSq_mul, mul_comm]
  have pair (x : ℝ) : (S+x)^5 + (S-x)^5 = 2*S^5 + 20*S^3*x^2 + 10*S*x^4 := by
    ring
  calc
    _ = ((S+2*A)^5 + (S-2*A)^5 + ((S+(A-h*B))^5 + (S-(A-h*B))^5) +
      ((S+(-A-h*B))^5 + (S-(-A-h*B))^5)) / 6 := by
      simp only [complexPowTen, step, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      simp [sixPhases, A, B, h, Complex.mul_re, Complex.mul_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    _ = S^5 + 20*S^3*T + 30*S*T^2 := by
      rw [pair, pair, pair]
      linear_combination (10/3*S^3)*moment2 + (5/3*S)*moment4
    _ = _ := by
      rw [hT]
      dsimp [S, momentPolynomial]
      ring

private def latitude (j : Fin 6) : ℝ := (j.val : ℝ) / 5

private def baseWeights : Fin 6 → ℝ :=
  ![19/48, 25/16, 25/24, 25/24, 25/16, 19/48]

private def cubicWeights : Fin 6 → ℝ :=
  ![-1133/1200, -35/48, 65/24, -65/24, 35/48, 1133/1200]

private def fifthWeights : Fin 6 → ℝ :=
  ![-1019/240, 775/48, -725/24, 725/24, -775/48, 1019/240]

private lemma latitudeBounds (j : Fin 6) :
    0 ≤ latitude j ∧ 0 ≤ 1-latitude j := by
  fin_cases j <;> norm_num [latitude]

private lemma momentsCubic (u v η : ℝ) :
    ∑ j : Fin 6, (baseWeights j + η*cubicWeights j) *
        momentPolynomial (latitude j*u) ((1-latitude j)*v) =
      (u+v)^5 + η*(u+v)^2*(u-v)^3 := by
  simp [Fin.sum_univ_succ, latitude, baseWeights, cubicWeights, momentPolynomial]
  ring

private lemma momentsFifth (u v η : ℝ) :
    ∑ j : Fin 6, (baseWeights j + η*fifthWeights j) *
        momentPolynomial (latitude j*u) ((1-latitude j)*v) =
      (u+v)^5 + η*(u-v)^5 := by
  simp [Fin.sum_univ_succ, latitude, baseWeights, fifthWeights, momentPolynomial]
  ring

private def frameWeight (ε : ℝ) (b : Bool) (j : Fin 6) : ℝ :=
  if b then (baseWeights j + (2*ε)*fifthWeights j) / (12*32)
  else (baseWeights j + (2*ε)*cubicWeights j) / 12

private lemma frameWeight_pos {ε : ℝ} (hpos : 0 < ε) (hsmall : ε < 1/1000)
    (b : Bool) (j : Fin 6) : 0 < frameWeight ε b j := by
  cases b <;> fin_cases j <;>
    norm_num [frameWeight, baseWeights, cubicWeights, fifthWeights] <;> linarith

private def latitudeForm (j k : Fin 6) (u v : ℂ) : ℂ :=
  (Real.sqrt (latitude j) : ℂ) * u + sixPhases k * (Real.sqrt (1-latitude j) : ℂ) * v

private lemma latitudePhaseAverage (j : Fin 6) (u v : ℂ) :
    (∑ k : Fin 6, ‖latitudeForm j k u v‖ ^ (10 : ℕ)) / 6 =
      momentPolynomial (latitude j * normSq u) ((1-latitude j) * normSq v) := by
  have lh := latitudeBounds j
  simp only [latitudeForm, mul_assoc]
  rw [sixPhaseAverage, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal,
    Real.mul_self_sqrt lh.1, Real.mul_self_sqrt lh.2]

abbrev FrameIndex := Bool × Fin 6 × Fin 6

private instance frameExponent : Fact (1 ≤ (10 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev FrameSpace := PiLp (10 : ℝ≥0∞) (fun _ : FrameIndex => ℂ)

private def frameForm (b : Bool) (j k : Fin 6) (z : E) : ℂ :=
  if b then latitudeForm j k (z 0 + z 1) (z 0 - z 1)
  else latitudeForm j k (z 0) (z 1)

def frame (ε : ℝ) : E →ₗ[ℂ] FrameSpace where
  toFun z := WithLp.toLp _ (fun i => ((frameWeight ε i.1 i.2.1 ^ (1/10 : ℝ) : ℝ) : ℂ) *
    frameForm i.1 i.2.1 i.2.2 z)
  map_add' x y := by
    ext i
    rcases i with ⟨b, j, k⟩
    cases b <;>
      simp [frameForm, latitudeForm, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    rcases i with ⟨b, j, k⟩
    cases b <;>
      simp [frameForm, latitudeForm, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma rpowToTen (a : ℝ) (ha : 0 ≤ a) :
    (a ^ (1/10 : ℝ)) ^ (10 : ℕ) = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

private lemma normCoordTen {ε : ℝ} (hpos : 0 < ε) (hsmall : ε < 1/1000) (z : E)
    (i : FrameIndex) : ‖frame ε z i‖ ^ (10 : ℕ) =
      frameWeight ε i.1 i.2.1 * ‖frameForm i.1 i.2.1 i.2.2 z‖ ^ (10 : ℕ) := by
  have h := (frameWeight_pos hpos hsmall i.1 i.2.1).le
  change ‖((frameWeight ε i.1 i.2.1 ^ (1/10 : ℝ) : ℝ) : ℂ) *
    frameForm i.1 i.2.1 i.2.2 z‖ ^ (10 : ℕ) = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h _),
    mul_pow, rpowToTen _ h]

private lemma frameNormSum (z : FrameSpace) :
    ‖z‖ ^ (10 : ℕ) = ∑ i : FrameIndex, ‖z i‖ ^ (10 : ℕ) := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (10 : ℝ≥0∞).toReal)]
  have same (v : ℝ) : v ^ (10 : ℝ) = v ^ (10 : ℕ) := Real.rpow_natCast v 10
  simp only [ENNReal.toReal_ofNat, same]
  exact rpowToTen _ (sum_nonneg (f := fun i : FrameIndex => ‖z i‖ ^ (10 : ℕ))
    (fun _ _ => by positivity))

theorem euclideanSq (z : E) :
    ‖z‖ ^ 2 = normSq (z 0) + normSq (z 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm]

theorem perturbation_continuous : Continuous perturbation := by
  unfold perturbation
  fun_prop

theorem perturbation_bound (z : E) : |perturbation z| ≤ 2 * (‖z‖ ^ 2)^5 := by
  have h₁ : |‖z 0‖ ^ 2 - ‖z 1‖ ^ 2| ≤ ‖z‖ ^ 2 := by
    rw [euclideanSq, Complex.sq_norm, Complex.sq_norm]
    apply abs_le.mpr
    constructor <;> linarith only [normSq_nonneg (z 0), normSq_nonneg (z 1)]
  have h₂ : |2 * (z 0 * star (z 1)).re| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * ‖z 0 * star (z 1)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ ≤ _ := by
        rw [norm_mul, norm_star, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]
  unfold perturbation
  calc
    _ ≤ |(‖z‖ ^ 2)^2 * (‖z 0‖^2 - ‖z 1‖^2)^3| + |(2*(z 0*star (z 1)).re)^5| :=
      abs_add_le _ _
    _ ≤ (‖z‖ ^ 2)^2 * (‖z‖ ^ 2)^3 + (‖z‖ ^ 2)^5 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, abs_pow]
      gcongr
    _ = _ := by ring

private lemma frameAxis (ε : ℝ) (b : Bool) (z : E) :
    ∑ j : Fin 6, ∑ k : Fin 6, frameWeight ε b j * ‖frameForm b j k z‖ ^ (10 : ℕ) =
      if b then
        (1/64) * ((normSq (z 0 + z 1) + normSq (z 0 - z 1))^5 +
          (2*ε) * (normSq (z 0 + z 1) - normSq (z 0 - z 1))^5)
      else
        (1/2) * ((normSq (z 0) + normSq (z 1))^5 +
          (2*ε) * (normSq (z 0) + normSq (z 1))^2 * (normSq (z 0) - normSq (z 1))^3) := by
  have phaseSum (j : Fin 6) (u v : ℂ) :
      ∑ k : Fin 6, ‖latitudeForm j k u v‖ ^ (10 : ℕ) =
        6 * momentPolynomial (latitude j * normSq u) ((1-latitude j) * normSq v) := by
    linarith [latitudePhaseAverage j u v]
  cases b
  · simp only [Bool.false_eq_true, if_false, frameForm, frameWeight, ← mul_sum, phaseSum]
    rw [← momentsCubic (normSq (z 0)) (normSq (z 1)) (2*ε), mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [if_true, frameForm, frameWeight, ← mul_sum, phaseSum]
    rw [← momentsFifth (normSq (z 0 + z 1)) (normSq (z 0 - z 1)) (2*ε), mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem frame_norm_pow {ε : ℝ} (hpos : 0 < ε) (hsmall : ε < 1/1000) (z : E) :
    ‖frame ε z‖ ^ (10 : ℕ) = (‖z‖ ^ 2)^5 + ε * perturbation z := by
  rw [frameNormSum]
  simp_rw [normCoordTen hpos hsmall]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, frameAxis, Bool.false_eq_true,
    if_false, if_true, normSq_add, normSq_sub]
  rw [euclideanSq]
  unfold perturbation
  rw [euclideanSq, Complex.sq_norm, Complex.sq_norm]
  simp only [star_def]
  ring

theorem frame_injective {ε : ℝ} (hpos : 0 < ε) (hsmall : ε < 1/1000) :
    Function.Injective (frame ε) := by
  intro x y hxy
  have hz : frame ε (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have hEq : (‖x-y‖ ^ 2)^5 + ε * perturbation (x-y) = 0 := by
    rw [← frame_norm_pow hpos hsmall, hz, norm_zero, zero_pow (by decide)]
  by_contra h
  have hQ : 0 < (‖x-y‖ ^ 2)^5 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    positivity
  have hL := (abs_le.mp (perturbation_bound (x-y))).1
  have hL' := mul_le_mul_of_nonneg_left hL hpos.le
  have hε : 2*ε < 1 := by linarith
  have hG := mul_lt_mul_of_pos_right hε hQ
  nlinarith only [hEq, hL', hG]

end

end MO489452

open Filter Set Topology
open scoped InnerProductSpace

namespace MO489452

private def radiusSq {E : Type*} [Norm E] (x : E) : ℝ := ‖x‖ ^ 2

private def fifthDifference (s t : ℝ) : ℝ :=
  s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4

private lemma fifthDifference_pos {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    0 < fifthDifference s t := by
  unfold fifthDifference
  positivity

private lemma fifthDifference_mul (s t : ℝ) :
    (s - t) * fifthDifference s t = s ^ 5 - t ^ 5 := by
  unfold fifthDifference
  ring

private lemma phase_radiusSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (a : ℂ) (ha : ‖a‖ = 1) :
    radiusSq (x + a • y) = radiusSq x + radiusSq y + 2 * (a * ⟪x,y⟫_ℂ).re := by
  simp only [radiusSq, @norm_add_sq ℂ, norm_smul, ha, one_mul, inner_smul_right]
  change ‖x‖ ^ 2 + 2 * (a * ⟪x,y⟫_ℂ).re + ‖y‖ ^ 2 = _
  ring

private lemma orthogonal_of_phase_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ a : ℂ, ‖a‖ = 1 → 2 ≤ radiusSq (x + a • y)) : ⟪x,y⟫_ℂ = 0 := by
  have hl (a : ℂ) (ha : ‖a‖ = 1) : 0 ≤ (a * ⟪x,y⟫_ℂ).re := by
    have hh := h a ha
    rw [phase_radiusSq x y a ha] at hh
    simp only [radiusSq, hx, hy, one_pow] at hh
    linarith
  have h₁ := hl 1 (by simp)
  have h₂ := hl (-1) (by simp)
  have h₃ := hl Complex.I (by simp)
  have h₄ := hl (-Complex.I) (by simp)
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re] at h₁ h₂ h₃ h₄
  apply Complex.ext
  · simp only [Complex.zero_re]; linarith
  · simp only [Complex.zero_im]; linarith

private lemma phase_opposites {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (a : ℂ) (ha : ‖a‖ = 1) :
    ‖x + a • y‖ = ‖x + (-a) • y‖ ∧ ⟪x + a • y,x + (-a) • y⟫_ℂ = 0 := by
  have hqa (b : ℂ) (hb : ‖b‖ = 1) : radiusSq (x + b • y) = 2 := by
    rw [phase_radiusSq x y b hb]
    norm_num [radiusSq, hx, hy, hxy]
  have har := hqa a ha
  have hbr := hqa (-a) (by simp [ha])
  have hyx := inner_eq_zero_symm.mp hxy
  constructor
  · exact le_antisymm
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
        (har.trans hbr.symm).le)
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
        (hbr.trans har.symm).le)
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hxy, hyx,
        inner_self_eq_norm_sq_to_K, hx, hy, mul_zero, add_zero, zero_add]
    have hconj : a * (starRingEnd ℂ) a = 1 := by
      rw [mul_comm, Complex.conj_mul', ha]
      norm_num
    norm_num [mul_neg, hconj]

/-- A small continuous perturbation with a nonzero higher phase harmonic strictly lowers
the worst best-phase radius. The hypotheses express the needed algebraic properties without
using a chosen coordinate system. -/
theorem smallPerturbation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [ProperSpace E] (P : E → ℝ) (C upper : ℝ) (hC : 0 < C) (hu : 0 < upper)
    (hP : Continuous P) (hbound : ∀ x, |P x| ≤ C * (‖x‖ ^ 2) ^ 5)
    (hodd : ∀ u v, ‖u‖ = ‖v‖ → ⟪u,v⟫_ℂ = 0 → P u + P v = 0)
    (hnonlinear : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫_ℂ = 0 → ∀ c : ℂ,
      ∃ a : ℂ, ‖a‖ = 1 ∧ P (x + a • y) ≠ (a * c).re) :
    ∃ e : ℝ, 0 < e ∧ e < upper ∧
      ∀ x y, (‖x‖ ^ 2) ^ 5 + e * P x = 1 → (‖y‖ ^ 2) ^ 5 + e * P y = 1 →
        ∃ a : ℂ, ‖a‖ = 1 ∧ (‖x + a • y‖ ^ 2) ^ 5 + e * P (x + a • y) < 32 := by
  classical
  change ∃ e : ℝ, 0 < e ∧ e < upper ∧
      ∀ x y, radiusSq x ^ 5 + e * P x = 1 → radiusSq y ^ 5 + e * P y = 1 →
        ∃ a : ℂ, ‖a‖ = 1 ∧ radiusSq (x + a • y) ^ 5 + e * P (x + a • y) < 32
  by_contra! h
  let r := min (upper / 2) (1 / (2 * C))
  let e : ℕ → ℝ := fun n => r / ((n : ℝ) + 1)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hden (n : ℕ) : 1 ≤ (n : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hePos (n : ℕ) : 0 < e n := div_pos hr (by positivity)
  have heLe (n : ℕ) : e n ≤ r := div_le_self hr.le (hden n)
  have heUpper (n : ℕ) : e n < upper :=
    (heLe n).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have heC (n : ℕ) : e n * C ≤ 1 / 2 := by
    have h₁ : e n ≤ 1 / (2 * C) := (heLe n).trans (min_le_right _ _)
    have h₂ := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp h₁
    linarith
  have helim : Tendsto e atTop (𝓝 0) := by
    have h₀ := tendsto_const_nhds (x := r) (f := (atTop : Filter ℕ))
    simpa [e, div_eq_mul_inv] using
      h₀.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose x y hx hy hphase using fun n => h (e n) (hePos n) (heUpper n)
  have hbounded (n : ℕ) (w : E) (hw : radiusSq w ^ 5 + e n * P w = 1) :
      w ∈ Metric.closedBall (0 : E) 2 := by
    have hL := mul_le_mul_of_nonneg_left (abs_le.mp (hbound w)).1 (hePos n).le
    change e n * -(C * radiusSq w ^ 5) ≤ e n * P w at hL
    have hR := mul_le_mul_of_nonneg_right (heC n) (show 0 ≤ radiusSq w ^ 5 by
      unfold radiusSq; positivity)
    have hW : radiusSq w ^ 5 ≤ 2 := by nlinarith only [hL, hR, hw]
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      (by decide : 10 ≠ 0)).mp
    rw [← show (2 : ℕ) * 5 = 10 by decide, pow_mul]
    exact hW.trans (by norm_num)
  obtain ⟨p, _, φ, hφ, hp⟩ := ((isCompact_closedBall (0 : E) 2).prod
    (isCompact_closedBall (0 : E) 2)).tendsto_subseq
      (x := fun n => (x n, y n)) (fun n => ⟨hbounded n (x n) (hx n), hbounded n (y n) (hy n)⟩)
  let X := x ∘ φ
  let Y := y ∘ φ
  let ε := e ∘ φ
  have hXY : Tendsto (fun n => (X n, Y n)) atTop (𝓝 p) := hp
  have hcf : Continuous (fun a : E × E => a.1) := continuous_fst
  have hcs : Continuous (fun a : E × E => a.2) := continuous_snd
  have hX : Tendsto X atTop (𝓝 p.1) := (hcf.tendsto p).comp hXY
  have hY : Tendsto Y atTop (𝓝 p.2) := (hcs.tendsto p).comp hXY
  have hε : Tendsto ε atTop (𝓝 0) := helim.comp hφ.tendsto_atTop
  have hεpos (n : ℕ) : 0 < ε n := hePos (φ n)
  have hnormLim {w : ℕ → E} {w₀ : E} (hw : Tendsto w atTop (𝓝 w₀))
      (heq : ∀ n, radiusSq (w n) ^ 5 + ε n * P (w n) = 1) : ‖w₀‖ = 1 := by
    have ht : Tendsto (fun n => radiusSq (w n) ^ 5 + ε n * P (w n)) atTop
        (𝓝 (radiusSq w₀ ^ 5)) := by
      simpa only [radiusSq, zero_mul, add_zero, Function.comp_apply] using
        ((hw.norm.pow 2).pow 5).add (hε.mul ((hP.tendsto w₀).comp hw))
    have ht' : Tendsto (fun n => radiusSq (w n) ^ 5 + ε n * P (w n)) atTop
        (𝓝 1) := by simpa only [heq] using tendsto_const_nhds (x := (1 : ℝ))
    have he := tendsto_nhds_unique ht ht'
    have he' : ‖w₀‖ ^ (10 : ℕ) = 1 ^ (10 : ℕ) := by
      simpa only [radiusSq, ← pow_mul, one_pow] using he
    exact le_antisymm
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : 10 ≠ 0)).mp he'.le)
      ((pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) (by decide : 10 ≠ 0)).mp he'.ge)
  have hXu : ‖p.1‖ = 1 := hnormLim hX (fun n => hx (φ n))
  have hYu : ‖p.2‖ = 1 := hnormLim hY (fun n => hy (φ n))
  have hzLim (a : ℂ) : Tendsto (fun n => X n + a • Y n) atTop (𝓝 (p.1 + a • p.2)) :=
    hX.add (hY.const_smul a)
  have hzLower (a : ℂ) (ha : ‖a‖ = 1) : 2 ≤ radiusSq (p.1 + a • p.2) := by
    have ht : Tendsto (fun n => radiusSq (X n + a • Y n) ^ 5 +
        ε n * P (X n + a • Y n)) atTop (𝓝 (radiusSq (p.1 + a • p.2) ^ 5)) := by
      simpa only [radiusSq, zero_mul, add_zero, Function.comp_apply] using
        (((hzLim a).norm.pow 2).pow 5).add (hε.mul ((hP.tendsto _).comp (hzLim a)))
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by unfold radiusSq; positivity) (by decide : 5 ≠ 0)).mp
    have hlim := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (32 : ℝ))) ht
      (fun n => hphase (φ n) a ha)
    norm_num at *
    exact hlim
  have hOrth := orthogonal_of_phase_lower p.1 p.2 hXu hYu hzLower
  have hzTwo (a : ℂ) (ha : ‖a‖ = 1) : radiusSq (p.1 + a • p.2) = 2 := by
    rw [phase_radiusSq p.1 p.2 a ha]
    norm_num [hXu, hYu, hOrth, radiusSq]
  -- Factor the fifth-power differences before dividing by the perturbation size.
  let d : ℕ → ℂ := fun n =>
    ⟨(⟪X n,Y n⟫_ℂ).re / ε n, (⟪X n,Y n⟫_ℂ).im / ε n⟩
  let L : ℂ → ℕ → ℝ := fun a n =>
    P (X n) / fifthDifference (radiusSq (X n)) 1 +
    P (Y n) / fifthDifference (radiusSq (Y n)) 1 -
    P (X n + a • Y n) / fifthDifference (radiusSq (X n + a • Y n)) 2
  let k : ℂ → ℝ := fun a => -P (p.1 + a • p.2) / 80
  have hSpos (w : E) (t : ℝ) (ht : 0 < t) : 0 < fifthDifference (radiusSq w) t :=
    fifthDifference_pos (sq_nonneg _) ht
  have hfract (n : ℕ) (w : E) (heq : radiusSq w ^ 5 + ε n * P w = 1) :
      radiusSq w - 1 = -ε n * (P w / fifthDifference (radiusSq w) 1) := by
    have hs := hSpos w 1 (by norm_num)
    rw [← mul_div_assoc, eq_div_iff hs.ne', fifthDifference_mul]
    norm_num at *
    linarith
  have hlower (a : ℂ) (ha : ‖a‖ = 1) (n : ℕ) : L a n ≤ 2 * (a * d n).re := by
    let W := X n + a • Y n
    have hz : 32 ≤ radiusSq W ^ 5 + ε n * P W := hphase (φ n) a ha
    have hs := hSpos W 2 (by norm_num)
    have hz' : -ε n * (P W / fifthDifference (radiusSq W) 2) ≤ radiusSq W - 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hs]
      rw [fifthDifference_mul]
      norm_num
      linarith
    have hx' := hfract n (X n) (hx (φ n))
    have hy' := hfract n (Y n) (hy (φ n))
    have hW : radiusSq W = radiusSq (X n) + radiusSq (Y n) + 2 * (a * ⟪X n,Y n⟫_ℂ).re :=
      phase_radiusSq (X n) (Y n) a ha
    have hd : ε n * (2 * (a * d n).re) = 2 * (a * ⟪X n,Y n⟫_ℂ).re := by
      simp only [d, Complex.mul_re]
      field_simp [(hεpos n).ne']
    apply (mul_le_mul_iff_right₀ (hεpos n)).mp
    rw [hd]
    dsimp only [L]
    change ε n * (P (X n) / fifthDifference (radiusSq (X n)) 1 +
      P (Y n) / fifthDifference (radiusSq (Y n)) 1 -
      P W / fifthDifference (radiusSq W) 2) ≤ _
    nlinarith only [hx', hy', hz', hW]
  have hnums : radiusSq p.1 = 1 ∧ radiusSq p.2 = 1 := by
    norm_num [radiusSq, hXu, hYu]
  have hoddXY := hodd p.1 p.2 (hXu.trans hYu.symm) hOrth
  have hterm {w : ℕ → E} {w₀ : E} (hw : Tendsto w atTop (𝓝 w₀))
      (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => P (w n) / fifthDifference (radiusSq (w n)) t) atTop
        (𝓝 (P w₀ / fifthDifference (radiusSq w₀) t)) := by
    have hcont : Continuous fun s : ℝ => fifthDifference s t := by
      unfold fifthDifference
      fun_prop
    exact ((hP.tendsto w₀).comp hw).div
      ((hcont.tendsto _).comp (hw.norm.pow 2)) (hSpos w₀ t ht).ne'
  have hLlim (a : ℂ) (ha : ‖a‖ = 1) : Tendsto (L a) atTop (𝓝 (k a)) := by
    have h := ((hterm hX 1 (by norm_num)).add (hterm hY 1 (by norm_num))).sub
      (hterm (hzLim a) 2 (by norm_num))
    rw [hnums.1, hnums.2, hzTwo a ha] at h
    have hval : P p.1 / fifthDifference 1 1 + P p.2 / fifthDifference 1 1 -
        P (p.1 + a • p.2) / fifthDifference 2 2 = k a := by
      dsimp only [k]
      norm_num [fifthDifference]
      linarith only [hoddXY]
    rw [hval] at h
    exact h
  have hkOpp (a : ℂ) (ha : ‖a‖ = 1) : -k (-a) = k a := by
    obtain ⟨hn, hi⟩ := phase_opposites p.1 p.2 hXu hYu hOrth a ha
    have haOdd := hodd _ _ hn hi
    dsimp only [k]
    linarith only [haOdd]
  -- Opposite phases give matching bounds in the limit, so only a first harmonic can remain.
  have hSqueeze (a : ℂ) (ha : ‖a‖ = 1) :
      Tendsto (fun n => 2 * (a * d n).re) atTop (𝓝 (k a)) := by
    have hHi := (hLlim (-a) (by simpa only [norm_neg] using ha)).neg
    rw [hkOpp a ha] at hHi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hLlim a ha) hHi (hlower a ha) ?_
    intro n
    have hNeg := hlower (-a) (by simpa only [norm_neg] using ha) n
    simp only [neg_mul, Complex.neg_re] at hNeg
    linarith only [hNeg]
  let d₀ : ℂ := ⟨k 1, -k Complex.I⟩
  obtain ⟨a, ha, hne⟩ := hnonlinear p.1 p.2 hXu hYu hOrth ((-80 : ℂ) * d₀)
  have hlin := (tendsto_const_nhds (x := a.re)).mul (hSqueeze 1 (by simp)) |>.add
    ((tendsto_const_nhds (x := a.im)).mul (hSqueeze Complex.I (by simp)))
  have hlimit : Tendsto (fun n => 2 * (a * d n).re) atTop (𝓝 (a * d₀).re) := by
    convert hlin using 1
    · funext n
      simp only [Complex.mul_re, one_mul, Complex.I_re, Complex.I_im]
      ring
    · simp only [Complex.mul_re, d₀]
      ring
  have hEq := tendsto_nhds_unique (hSqueeze a ha) hlimit
  apply hne
  change -P (p.1 + a • p.2) / 80 = (a * d₀).re at hEq
  calc
    P (p.1 + a • p.2) = -80 * (a * d₀).re := by linarith only [hEq]
    _ = (a * ((-80 : ℂ) * d₀)).re := by
      rw [show a * ((-80 : ℂ) * d₀) = ((-80 : ℝ) : ℂ) * (a * d₀) by push_cast; ring,
        Complex.re_ofReal_mul]

end MO489452

open Set

namespace MO489452

private abbrev Phase := {a : ℂ // ‖a‖ = 1}

private instance : Nonempty Phase := ⟨⟨1, by simp⟩⟩

private lemma normPhaseBddBelow {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x y : X) : BddBelow (Set.range fun a : Phase => ‖x + (a : ℂ) • y‖) := by
  exact ⟨0, fun _ ⟨a, ha⟩ => ha ▸ norm_nonneg (x + (a : ℂ) • y)⟩

/-- A pointwise strict best-phase bound becomes a strict bound on the James constant
by upper semicontinuity on the compact product of spheres. -/
theorem mu_pos_and_lt {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [ProperSpace X]
    (r : ℝ) (u v : X) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : ∀ a : ℂ, ‖a‖ = 1 → u + a • v ≠ 0)
    (hbound : ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℂ, ‖a‖ = 1 ∧ ‖x + a • y‖ < r) :
    0 < OMA.S_mo_489452.mu X ∧ OMA.S_mo_489452.mu X < r := by
  let S : Set (X × X) := Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : X) 1
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hmem (p : X × X) : p ∈ S ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := by
    simp [S]
  have hSnon : S.Nonempty := ⟨(u, v), (hmem _).mpr ⟨hu, hv⟩⟩
  let best : X × X → ℝ := fun p => ⨅ a : Phase, ‖p.1 + (a : ℂ) • p.2‖
  have hbest : UpperSemicontinuous best := by
    apply upperSemicontinuous_ciInf (f := fun (a : Phase) (p : X × X) => ‖p.1 + (a : ℂ) • p.2‖)
      (fun p => normPhaseBddBelow p.1 p.2)
    intro a
    have hcont : Continuous fun p : X × X => ‖p.1 + (a : ℂ) • p.2‖ := by
      fun_prop
    exact hcont.upperSemicontinuous
  obtain ⟨p, hp, hmax⟩ := (hbest.upperSemicontinuousOn S).exists_isMaxOn hSnon hS
  have hPcap : best p < r := by
    obtain ⟨a, ha, hlt⟩ := hbound _ _ ((hmem _).mp hp).1 ((hmem _).mp hp).2
    exact (ciInf_le (normPhaseBddBelow p.1 p.2) (⟨a, ha⟩ : Phase)).trans_lt hlt
  let values : Set ℝ := {s | ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ s = best (x,y)}
  have hvalues : ∀ s ∈ values, s ≤ best p := by
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact hmax ((hmem (x,y)).mpr ⟨hx, hy⟩)
  have hmemuv : best (u,v) ∈ values := ⟨u, v, hu, hv, rfl⟩
  have hcap : OMA.S_mo_489452.mu X ≤ best p := by
    change sSup values ≤ best p
    exact csSup_le ⟨_, hmemuv⟩ hvalues
  have hlow : best (u,v) ≤ OMA.S_mo_489452.mu X := by
    change best (u,v) ≤ sSup values
    exact le_csSup ⟨best p, hvalues⟩ hmemuv
  have hfix : Continuous fun a : ℂ => ‖u + a • v‖ := by fun_prop
  let U := Metric.sphere (0 : ℂ) 1
  have hU : IsCompact U := isCompact_sphere _ _
  have hUnon : U.Nonempty := ⟨1, by simp [U]⟩
  obtain ⟨a, ha, hmin⟩ := hU.exists_isMinOn hUnon hfix.continuousOn
  have ha' : ‖a‖ = 1 := by simpa [U] using ha
  have hphaseMin : 0 < best (u,v) := by
    have hminPos : 0 < ‖u + a • v‖ := norm_pos_iff.mpr (hpos a ha')
    apply hminPos.trans_le
    change ‖u + a • v‖ ≤ ⨅ b : Phase, ‖u + (b : ℂ) • v‖
    apply le_ciInf
    intro b
    exact hmin (by simpa [U] using b.property)
  exact ⟨hphaseMin.trans_le hlow, hcap.trans_lt hPcap⟩

/-- Normalizing the two coordinate vectors in an injective image preserves their
noncancellation under multiplication by a phase. -/
theorem range_unit_pair {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] Y) (hL : Function.Injective L) :
    ∃ u v : L.range, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ∀ a : ℂ, ‖a‖ = 1 → u + a • v ≠ 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
  have h₀ : e₀ ≠ 0 := by
    simp [e₀]
  have h₁ : e₁ ≠ 0 := by
    simp [e₁]
  let F := L.rangeRestrict
  have hF : Function.Injective F := by
    intro x y h
    exact hL (congrArg Subtype.val h)
  have hFne (x : EuclideanSpace ℂ (Fin 2)) (hx : x ≠ 0) : F x ≠ 0 := by
    intro h
    exact hx (hF (h.trans (map_zero F).symm))
  let s (x : EuclideanSpace ℂ (Fin 2)) : ℂ := (‖F x‖ : ℂ)⁻¹
  have hs (x : EuclideanSpace ℂ (Fin 2)) (hx : x ≠ 0) : s x ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hFne x hx)))
  have hunit (x : EuclideanSpace ℂ (Fin 2)) (hx : x ≠ 0) : ‖s x • F x‖ = 1 := by
    rw [norm_smul, show s x = (‖F x‖ : ℂ)⁻¹ from rfl, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hFne x hx))
  refine ⟨s e₀ • F e₀, s e₁ • F e₁, hunit e₀ h₀, hunit e₁ h₁, ?_⟩
  intro a _ h
  have hzero : s e₀ • e₀ + (a * s e₁) • e₁ = 0 := by
    apply hF
    simpa only [map_add, map_smul, map_zero, mul_smul] using h
  have hcoord := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hzero
  exact hs e₀ h₀ (by simpa [e₀, e₁, PiLp.single_apply] using hcoord)

end MO489452

open MO489452 in
theorem OMA.solution : type_of% @OMA.S_mo_489452.main := by
  obtain ⟨ε, hε, hupper, hbest⟩ := smallPerturbation perturbation 2 (1/1000)
    (by norm_num) (by norm_num) perturbation_continuous perturbation_bound
    perturbation_odd perturbation_nonlinear
  let L := frame ε
  let X := L.range
  letI : ProperSpace X := FiniteDimensional.proper ℂ X
  obtain ⟨u, v, hu, hv, hnoncancel⟩ := range_unit_pair L (frame_injective hε hupper)
  refine ⟨X, inferInstance, inferInstance,
    mu_pos_and_lt (Real.sqrt 2) u v hu hv hnoncancel ?_⟩
  intro x y hx hy
  obtain ⟨p, hp⟩ := x.property
  obtain ⟨q, hq⟩ := y.property
  have hx' : (‖p‖ ^ 2)^5 + ε * perturbation p = 1 := by
    rw [← frame_norm_pow hε hupper]
    change ‖L p‖ ^ (10 : ℕ) = 1
    rw [hp, show ‖(x : FrameSpace)‖ = 1 from hx]
    simp
  have hy' : (‖q‖ ^ 2)^5 + ε * perturbation q = 1 := by
    rw [← frame_norm_pow hε hupper]
    change ‖L q‖ ^ (10 : ℕ) = 1
    rw [hq, show ‖(y : FrameSpace)‖ = 1 from hy]
    simp
  obtain ⟨a, ha, hlt⟩ := hbest p q hx' hy'
  refine ⟨a, ha, ?_⟩
  have hz : ‖x + a • y‖ = ‖L (p + a • q)‖ := by
    change ‖(x : FrameSpace) + a • (y : FrameSpace)‖ = _
    rw [map_add, map_smul, hp, hq]
  have hp10 : ‖x + a • y‖ ^ (10 : ℕ) < (Real.sqrt 2) ^ (10 : ℕ) := by
    rw [hz]
    change ‖frame ε (p + a • q)‖ ^ (10 : ℕ) < Real.sqrt 2 ^ (10 : ℕ)
    rw [frame_norm_pow hε hupper]
    have hs : (Real.sqrt 2) ^ (10 : ℕ) = 32 := by
      rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hs]
    exact hlt
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 10)) hp10
