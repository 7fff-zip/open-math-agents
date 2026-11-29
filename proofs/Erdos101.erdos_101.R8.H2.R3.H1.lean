import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! Unit-circle inversion turns the incident circles into a unit dot-product configuration. -/

-- Credit: @futurum-dev. Reduction by @Oceanswave.
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H1 := by
  classical
  intro S U h0 hle heq
  let inv := inversion (0 : ℝ²) 1
  have hinj : Function.Injective inv := inversion_injective _ one_ne_zero
  -- The coordinate formula identifies the reduction's map with Mathlib's sphere inversion.
  have hnorm (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hInv (q : ℝ²) : inv q = (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q := by
    simp [inv, inversion, dist_zero_right, hnorm, one_div]
  have hkey (q) (hq : q ∈ S) (u : ℝ²) :
      inv q 0 * u 0 + inv q 1 * u 1 = 1 ↔
        q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
    have hn : q ≠ 0 := fun h => h0 (h ▸ hq)
    have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    rw [hnorm] at hne
    simp only [hInv, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_add,
      mul_comm (q 0) (u 0), mul_comm (q 1) (u 1), inv_mul_eq_one₀ hne]
  let P := S.image inv
  have hcard (u : ℝ²) : (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
      (S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    dsimp only [P]
    rw [filter_image, card_image_of_injective _ hinj]
    rw [filter_congr (fun q hq => hkey q hq u)]
  refine ⟨P, card_image_of_injective _ hinj, fun u => ?_, fun u hu => ?_⟩
  · by_cases hu : u = 0
    · simp [hu]
    · exact (hcard u).trans_le (hle u hu)
  · exact (hcard u).trans (heq u hu).2
