import OMAStatements.S_mo_73551
import Mathlib

-- Problem: Smoothness along rays sufficient for global smoothness (MathOverflow 73551)
-- Disproof (A. Stacey's comment: f(v) = |v| g(v/|v|) with g odd and not smooth), here with
-- d = 2 and f(x, y) = x^3 / (x^2 + y^2), f(0) = 0. Then f(t v) = t f(v), so f is linear on
-- every line through 0, but v ↦ f(v) is not linear (f(1,0) = 1, f(0,1) = 0, f(1,1) = 1/2),
-- so f is not even differentiable at 0.

namespace OMA.P73551

noncomputable def F (p : Fin 2 → ℝ) : ℝ := p 0 ^ 3 / (p 0 ^ 2 + p 1 ^ 2)

theorem F_smul (t : ℝ) (v : Fin 2 → ℝ) : F (t • v) = t * F v := by
  unfold F
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    rw [show (t * v 0) ^ 3 = (t * v 0 ^ 3) * t ^ 2 by ring,
      show (t * v 0) ^ 2 + (t * v 1) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * t ^ 2 by ring,
      mul_div_mul_right _ _ ht2, mul_div_assoc]

end OMA.P73551

open OMA.P73551 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73551.main) := by
  intro h
  obtain ⟨U, hU, hF⟩ := h 2 F 1 one_pos (fun v => by
    have : (fun t : ℝ => F (t • v)) = fun t => t * F v := funext (fun t => F_smul t v)
    rw [this]
    exact (contDiff_id.mul contDiff_const).contDiffOn)
  have hd : DifferentiableAt ℝ F 0 :=
    (hF.contDiffAt hU).differentiableAt (by simp)
  have key : ∀ v : Fin 2 → ℝ, fderiv ℝ F 0 v = F v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt F (fderiv ℝ F 0) ((fun t : ℝ => t • v) 0) := by
      simpa using hd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (fun t : ℝ => F (t • v)) (F v) 0 := by
      have : (fun t : ℝ => F (t • v)) = fun t => t * F v := funext (fun t => F_smul t v)
      rw [this]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (F v)
    have := h3.unique h4
    simpa using this
  have e : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> simp
  have := key ![1, 1]
  rw [e, map_add, key, key] at this
  norm_num [F] at this
