import OMAStatements.S_mo_168714
import Mathlib

open scoped BigOperators
open OMA.S_mo_168714

theorem OMA.solution : type_of% @OMA.S_mo_168714.main := by
  intro n A hA
  let S := Metric.sphere (0 : Fin (n + 1) → ℝ) 1
  have hnorm (y : Fin (n + 1) → ℝ) : y ∈ S ↔ ‖y‖ = 1 := by
    simp [S]
  have hpos (y : Fin (n + 1) → ℝ) (hy : y ≠ 0) (i : Fin (n + 1)) :
      0 < rowSquareSum A y i := by
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    apply lt_of_lt_of_le (show 0 < (A i k * y k) ^ 2 by
      exact sq_pos_of_ne_zero (mul_ne_zero (hA i k).ne' hk))
    exact Finset.single_le_sum (f := fun j => (A i j * y j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hnonzero (y : Fin (n + 1) → ℝ) (hy : y ∈ S) : y ≠ 0 := by
    intro h
    have hh := (hnorm y).mp hy
    simp [h] at hh
  have hcont : ContinuousOn (score A) S := by
    unfold score
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).pow 2
    · apply Continuous.continuousOn
      exact continuous_finsetSum _ fun j _ => (continuous_const.mul (continuous_apply j)).pow 2
    · intro y hy
      exact (hpos y (hnonzero y hy) i).ne'
  have hS : S.Nonempty := by
    refine ⟨fun _ => 1, (hnorm _).mpr ?_⟩
    simp
  obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).exists_isMaxOn hS hcont
  have hrow (x z : Fin (n + 1) → ℝ) (hz : z ≠ 0) (i : Fin (n + 1)) :
      (∑ j, (x i * A i j * z j - 1) ^ 2) =
        rowSquareSum A z i * (x i - firstScaling A z i) ^ 2 +
          ((n + 1 : ℕ) : ℝ) - (rowSum A z i) ^ 2 / rowSquareSum A z i := by
    have hquad :
        (∑ j, (x i * A i j * z j - 1) ^ 2) =
          rowSquareSum A z i * (x i) ^ 2 - 2 * rowSum A z i * x i + ((n + 1 : ℕ) : ℝ) := by
      calc
        _ = ∑ j, ((A i j * z j) ^ 2 * (x i) ^ 2 - 2 * (A i j * z j) * x i + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          simp only [rowSquareSum, rowSum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hquad]
    unfold firstScaling
    field_simp [(hpos z hz i).ne']
    ring
  have hexpand (x z : Fin (n + 1) → ℝ) (hz : z ≠ 0) :
      loss A x z = (∑ i, rowSquareSum A z i * (x i - firstScaling A z i) ^ 2) +
        (((n + 1 : ℕ) : ℝ) ^ 2 - score A z) := by
    unfold loss score
    simp_rw [hrow x z hz, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hopt (z : Fin (n + 1) → ℝ) (hz : z ≠ 0) :
      loss A (firstScaling A z) z = ((n + 1 : ℕ) : ℝ) ^ 2 - score A z := by
    rw [hexpand _ _ hz]
    simp
  have hy' : y ≠ 0 := hnonzero y hy
  refine ⟨y, (hnorm y).mp hy, fun z hz => hmax ((hnorm z).mpr hz), ?_⟩
  intro x z
  by_cases hz : z = 0
  · have ht : loss A (firstScaling A y) y ≤ loss A 0 y := by
      rw [hopt y hy', hexpand 0 y hy']
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hpos y hy' i).le (sq_nonneg _))
    simpa [loss, hz] using ht
  · let a := ‖z‖
    have ha : a ≠ 0 := norm_ne_zero_iff.mpr hz
    let w := a⁻¹ • z
    have hw : w ∈ S := by
      apply (hnorm w).mpr
      rw [show w = a⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg z)]
      exact inv_mul_cancel₀ ha
    let v := a • x
    have hEq : loss A v w = loss A x z := by
      unfold loss
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change ((a * x i) * A i j * (a⁻¹ * z j) - 1) ^ 2 =
        (x i * A i j * z j - 1) ^ 2
      field_simp
    rw [← hEq, hopt y hy', hexpand v w (hnonzero w hw)]
    have hh : score A w ≤ score A y := hmax hw
    have hnonneg : 0 ≤ ∑ i, rowSquareSum A w i * (v i - firstScaling A w i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hpos w (hnonzero w hw) i).le (sq_nonneg _)
    linarith
