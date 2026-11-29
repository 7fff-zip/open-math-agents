import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11
import Mathlib

/-! A shared autocorrelation identity gives both Fourier moment estimates. -/

open Finset

namespace U2Inverse

variable {p : ℕ} [Fact p.Prime]

private noncomputable def e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
private noncomputable def F (g : ZMod p → ℝ) (ξ : ZMod p) : ℂ := ∑ x, (g x : ℂ) * e (ξ * x)
private def C (g : ZMod p → ℝ) (h : ZMod p) : ℝ := ∑ x, g x * g (x + h)

private lemma corr (g : ZMod p → ℝ) (ξ : ZMod p) :
    F (C g) ξ = ((‖F g ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [F, C, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)
    (fun y => (g x : ℂ) * e (-(ξ * x)) * ((g y : ℂ) * e (ξ * y)))]
  refine sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, show -(ξ * x) + ξ * (x + h) = ξ * h by ring]

private lemma parseval (g : ZMod p → ℝ) :
    ∑ ξ, ‖F g ξ‖ ^ 2 = (p : ℝ) * ∑ x, g x ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [← corr]
  simp only [F]
  rw [sum_comm]
  have orth (h : ZMod p) : ∑ ξ : ZMod p, e (ξ * h) = if h = 0 then (p : ℂ) else 0 := by
    simpa [ZMod.card, e] using AddChar.sum_mulShift h (ZMod.isPrimitive_stdAddChar p)
  simp only [← mul_sum, orth, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, C, add_zero]
  rw [mul_comm]
  congr 1
  simp [sq]

private lemma parallelograms (g : ZMod p → ℝ) :
    ∑ x, ∑ h, ∑ k, g x * g (x + h) * g (x + k) * g (x + h + k) = ∑ h, C g h ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sq, C, sum_mul_sum]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ fun k => ?_
  simp only [Equiv.coe_addLeft, add_right_comm x h k]
  ring

end U2Inverse

open U2Inverse in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11.H2 := by
  intro p _ g hg
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξ, -, hξ⟩ := exists_max_image (univ : Finset (ZMod p))
    (fun j => ‖F g j‖ ^ 2) ⟨0, mem_univ _⟩
  refine ⟨ξ, ?_⟩
  have hF : F g ξ = ∑ x : ZMod p, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
    simp only [F, e, ZMod.stdAddChar_apply, ZMod.toCircle_apply, mul_comm ξ]
  rw [← hF, parallelograms]
  have hg₂ : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
    simpa [ZMod.card] using
      (sum_le_sum (fun x (_ : x ∈ (univ : Finset (ZMod p))) =>
        show g x ^ 2 ≤ 1 by have := abs_le.mp (hg x); nlinarith))
  apply le_of_mul_le_mul_left _ hp
  calc (p : ℝ) * ∑ h, C g h ^ 2 = ∑ j, (‖F g j‖ ^ 2) ^ 2 := by
        rw [← parseval (C g)]
        simp [corr]
    _ ≤ ∑ j, ‖F g ξ‖ ^ 2 * ‖F g j‖ ^ 2 :=
      sum_le_sum fun j hj => by
        rw [sq (‖F g j‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (hξ j hj) (sq_nonneg _)
    _ = ‖F g ξ‖ ^ 2 * ((p : ℝ) * ∑ x, g x ^ 2) := by rw [← mul_sum, parseval]
    _ ≤ ‖F g ξ‖ ^ 2 * ((p : ℝ) * p) := by gcongr
    _ = (p : ℝ) * (p * ‖F g ξ‖ ^ 2) := by ring
