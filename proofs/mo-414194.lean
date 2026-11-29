import OMAStatements.S_mo_414194
import Mathlib

-- Example: X = polynomial functions on [0,1] with the sup norm, T p = (1 + t) p.
-- ‖p‖ ≤ ‖T p‖ since 1 + t ≥ 1; the range is dense by Weierstrass (approximate f / (1 + t));
-- 1 is not in the range, since (1 + t) p = 1 on [0,1] would force it at t = -1.

namespace OMA.P414194

open Polynomial

abbrev S : Set ℝ := Set.Icc (0 : ℝ) 1

noncomputable abbrev P : Submodule ℝ C(S, ℝ) := (polynomialFunctions S).toSubmodule

noncomputable def g : C(S, ℝ) := (1 + X : ℝ[X]).toContinuousMapOn S

theorem g_apply (t : S) : g t = 1 + (t : ℝ) := by
  simp [g]

theorem g_mem : g ∈ polynomialFunctions S :=
  ⟨1 + X, trivial, rfl⟩

theorem one_le_g (t : S) : 1 ≤ g t := by
  rw [g_apply]; linarith [t.2.1]

noncomputable def Tl : P →ₗ[ℝ] P where
  toFun x := ⟨g * x, (polynomialFunctions S).mul_mem g_mem x.2⟩
  map_add' x y := by ext t; simp [mul_add]
  map_smul' c x := by ext t; simp

noncomputable def T : P →L[ℝ] P :=
  Tl.mkContinuous ‖g‖ fun x => by
    change ‖g * (x : C(S, ℝ))‖ ≤ ‖g‖ * ‖(x : C(S, ℝ))‖
    exact norm_mul_le _ _

theorem T_coe (x : P) : ((T x : P) : C(S, ℝ)) = g * x := rfl

theorem lower (x : P) : ‖x‖ ≤ 1 * ‖T x‖ := by
  rw [one_mul]
  change ‖(x : C(S, ℝ))‖ ≤ ‖((T x : P) : C(S, ℝ))‖
  rw [T_coe]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
  refine le_trans ?_ ((g * (x : C(S, ℝ))).norm_coe_le_norm t)
  rw [ContinuousMap.mul_apply, norm_mul, Real.norm_eq_abs (g t),
    abs_of_pos (lt_of_lt_of_le one_pos (one_le_g t))]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_g t)

theorem inj : Function.Injective T := by
  intro x y h
  have h1 : ∀ t : S, g t * (x : C(S, ℝ)) t = g t * (y : C(S, ℝ)) t := fun t =>
    congrArg (fun z : P => (z : C(S, ℝ)) t) h
  apply Subtype.ext
  ext t
  exact mul_left_cancel₀ (lt_of_lt_of_le one_pos (one_le_g t)).ne' (h1 t)

theorem not_surj : ¬ Function.Surjective T := by
  intro h
  obtain ⟨x, hx⟩ := h ⟨1, (polynomialFunctions S).one_mem⟩
  obtain ⟨p, -, hp⟩ := x.2
  have key : ∀ t ∈ S, ((1 + X) * p - 1 : ℝ[X]).IsRoot t := by
    intro t ht
    have h1 := congrArg (fun y : P => (y : C(S, ℝ)) ⟨t, ht⟩) hx
    simp only [T_coe, ContinuousMap.mul_apply, g_apply] at h1
    have h2 : (x : C(S, ℝ)) ⟨t, ht⟩ = p.eval t := by
      rw [← hp]; simp
    simp only [IsRoot, eval_sub, eval_mul, eval_add, eval_one, eval_X]
    rw [← h2]
    simpa using sub_eq_zero.2 h1
  have h0 : ((1 + X) * p - 1 : ℝ[X]) = 0 :=
    eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (zero_lt_one' ℝ)).mono key)
  have := congrArg (eval (-1 : ℝ)) h0
  simp at this

theorem dense : Dense (Set.range T) := by
  rw [Metric.dense_iff]
  intro f r hr
  let h : C(S, ℝ) := ⟨fun t => (f : C(S, ℝ)) t / g t, by
    refine (f : C(S, ℝ)).continuous.div g.continuous fun t => ?_
    exact (lt_of_lt_of_le one_pos (one_le_g t)).ne'⟩
  have hgh : g * h = f := by
    ext t
    simp only [ContinuousMap.mul_apply, h, ContinuousMap.coe_mk]
    field_simp [(lt_of_lt_of_le one_pos (one_le_g t)).ne']
  have hε : 0 < r / (‖g‖ + 1) := div_pos hr (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 h _ hε
  let y : P := ⟨q.toContinuousMapOn S, ⟨q, trivial, rfl⟩⟩
  refine ⟨T y, ?_, y, rfl⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  change ‖(f : C(S, ℝ)) - g * q.toContinuousMapOn S‖ < r
  rw [← hgh, ← mul_sub]
  calc ‖g * (h - q.toContinuousMapOn S)‖ ≤ ‖g‖ * ‖h - q.toContinuousMapOn S‖ := norm_mul_le _ _
    _ ≤ (‖g‖ + 1) * ‖q.toContinuousMapOn S - h‖ := by
        rw [norm_sub_rev]; gcongr; linarith
    _ < (‖g‖ + 1) * (r / (‖g‖ + 1)) := by gcongr
    _ = r := by field_simp

end OMA.P414194

open OMA.P414194 in
theorem OMA.solution : type_of% @OMA.S_mo_414194.main :=
  ⟨P, inferInstance, inferInstance, T, inj, dense, ⟨1, lower⟩, not_surj⟩
