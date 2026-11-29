import OMAStatements.S_mo_419711
import Mathlib

namespace H419711
open OMA.S_mo_419711

abbrev V : Type := ℤ → ℂ

/-- shift: `(X f) n = f (n - 1)` -/
noncomputable def X : Module.End ℂ V where
  toFun f n := f (n - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def c (n : ℤ) : ℂ := (2 : ℂ) ^ (-n)

noncomputable def Y : Module.End ℂ V where
  toFun f n := c (n + 1) * f (n + 1)
  map_add' f g := by ext n; simp [mul_add]
  map_smul' a f := by ext n; simp; ring

lemma XY_apply (f : V) (n : ℤ) : (X * Y) f n = c n * f n := by
  simp [X, Y]

lemma YX_apply (f : V) (n : ℤ) : (Y * X) f n = c (n + 1) * f n := by
  simp [X, Y]

lemma c_rel (n : ℤ) : c n = 2 * c (n + 1) := by
  simp only [c, neg_add, zpow_add₀ (two_ne_zero : (2:ℂ) ≠ 0)]
  have : (2:ℂ) ^ n ≠ 0 := zpow_ne_zero _ two_ne_zero
  field_simp

noncomputable def ρ : R 2 →ₐ[ℂ] Module.End ℂ V :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ![X, Y], by
    rintro a b ⟨rfl, rfl⟩
    simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
    ext f n
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [XY_apply, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, YX_apply]
    rw [c_rel]; simp; ring⟩

lemma ρx : ρ (x 2) = X := by
  simp [ρ, x]

lemma ρy : ρ (y 2) = Y := by
  simp [ρ, y]

/-- The one-dimensional representation `x ↦ a`, `y ↦ b` when `a b = 0`. -/
noncomputable def χ (a b : ℂ) (hab : a * b = 0) : R 2 →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ![a, b], by
    rintro _ _ ⟨rfl, rfl⟩
    simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hab, mul_comm b a, hab]; simp⟩

lemma χx (a b : ℂ) (hab : a * b = 0) : χ a b hab (x 2) = a := by simp [χ, x]
lemma χy (a b : ℂ) (hab : a * b = 0) : χ a b hab (y 2) = b := by simp [χ, y]

lemma rel_xy : x 2 * y 2 = algebraMap ℂ (R 2) 2 * (y 2 * x 2) := by
  simp only [x, y, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom ℂ (rel 2))]
  apply RingQuot.mkAlgHom_rel
  exact ⟨rfl, rfl⟩

def v : V := fun n => if n = 0 then 1 else 0

lemma key : ρ (x 2 * y 2 - 1) v = 0 := by
  ext n
  rw [map_sub, map_mul, ρx, ρy, map_one, LinearMap.sub_apply, Pi.sub_apply, XY_apply]
  simp only [Module.End.one_apply, Pi.zero_apply, v]
  split_ifs with h
  · subst h; simp [c]
  · simp

lemma notTop : Ideal.span {x 2 * y 2 - 1} ≠ (⊤ : Ideal (R 2)) := by
  intro h
  have h1 : (1 : R 2) ∈ Ideal.span {x 2 * y 2 - 1} := h ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
  have h2 := congrArg (fun r => ρ r v) ha
  simp only [map_mul, Module.End.mul_apply, key, map_zero, map_one, Module.End.one_apply] at h2
  have h3 := congrFun h2 0
  simp [v] at h3

end H419711

open OMA.S_mo_419711 H419711 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419711.main) := by
  intro hmain
  have hq : ∀ n : ℕ, 0 < n → (2 : ℂ) ^ n ≠ 1 := by
    intro n hn h
    have h' : (2 : ℝ) ^ n = 1 := by exact_mod_cast h
    have : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    linarith
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal _ notTop
  obtain ⟨a, b, hab⟩ := hmain 2 two_ne_zero hq M hM
  have hmem : x 2 * y 2 - 1 ∈ M := hLM (Ideal.subset_span rfl)
  by_cases h0 : a * b = 0
  · -- the one-dimensional representation kills the span but not `x y - 1`
    have hle : M ≤ RingHom.ker (χ a b h0) := by
      rw [hab, Ideal.span_le]
      rintro r (rfl | rfl)
      · simp [χx]
      · simp [χy]
    have := hle hmem
    rw [RingHom.mem_ker] at this
    simp [χx, χy, h0] at this
  · -- the span is the whole ring
    apply hM.ne_top
    have hx : x 2 - algebraMap ℂ (R 2) a ∈ M := hab ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hy : y 2 - algebraMap ℂ (R 2) b ∈ M :=
      hab ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hc : ((2 - 1) * a * b) • (1 : R 2) ∈ M := by
      have e : ((2 - 1) * a * b) • (1 : R 2) =
          x 2 * (y 2 - b • 1) - (2 : ℂ) • (y 2 * (x 2 - a • 1))
          + b • (x 2 - a • 1) - (2 * a) • (y 2 - b • 1) := by
        have hxy : x 2 * y 2 = (2 : ℂ) • (y 2 * x 2) := by
          rw [rel_xy, Algebra.smul_def]
        simp only [mul_sub, mul_smul_comm, smul_sub, mul_one, smul_smul, hxy]
        module
      rw [e]
      have hx' : x 2 - a • (1 : R 2) ∈ M := by rwa [Algebra.smul_def, mul_one]
      have hy' : y 2 - b • (1 : R 2) ∈ M := by rwa [Algebra.smul_def, mul_one]
      refine M.sub_mem (M.add_mem (M.sub_mem (M.mul_mem_left _ hy')
        (Submodule.smul_of_tower_mem M _ (M.mul_mem_left _ hx')))
        (Submodule.smul_of_tower_mem M _ hx')) (Submodule.smul_of_tower_mem M _ hy')
    have hu : (2 - 1) * a * b ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero (by norm_num) h0
    rw [Ideal.eq_top_iff_one]
    have := Submodule.smul_of_tower_mem M ((2 - 1) * a * b)⁻¹ hc
    rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at this

