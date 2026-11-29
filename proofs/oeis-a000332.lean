import OMAStatements.S_oeis_a000332
import Mathlib.Tactic

open PowerSeries Filter
open scoped BigOperators Topology WithPiTopology

/-! First take the limit of the unpowered digit products, then use continuity
of the fifth power. The finite telescope is the standard geometric-sum identity. -/

-- First solve: @treybeathard-jpg (#10696).
-- Previous shorter proof: @titoreinaldo (#44160).
theorem OMA.solution : type_of% @OMA.S_oeis_a000332.main := by
  intro b hb
  let F (N : ℕ) : PowerSeries ℤ :=
    ∏ i ∈ Finset.range N, ∑ j ∈ Finset.range b, (X : PowerSeries ℤ) ^ (j * b^i)
  have hF (N : ℕ) : (1-X)*F N = 1-X^(b^N) := by
    induction N with
    | zero => simp [F]
    | succ N ih =>
      have hs : F (N+1) = F N *
          ∑ j ∈ Finset.range b, (X : PowerSeries ℤ)^(j*b^N) :=
        Finset.prod_range_succ _ N
      rw [hs, ← mul_assoc, ih]
      have g := geom_sum_mul_neg ((X : PowerSeries ℤ)^(b^N)) b
      rw [mul_comm] at g
      simpa only [← pow_mul, Nat.mul_comm (b^N), ← Nat.pow_succ'] using g
  let U := invOneSubPow ℤ 1
  have hU : U.val * (1-X) = 1 := by
    simpa only [invOneSubPow_inv_eq_one_sub_pow,pow_one] using (invOneSubPow ℤ 1).val_inv
  have hform (N : ℕ) : F N = U.val*(1-X^(b^N)) := by
    rw [← hF, ← mul_assoc, hU, one_mul]
  have hzero : Tendsto (fun N : ℕ => (X : PowerSeries ℤ)^(b^N)) atTop (𝓝 0) :=
    (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b))
  have hlim : Tendsto F atTop (𝓝 U.val) := by
    change Tendsto (fun N => F N) atTop _
    simp_rw [hform]
    simpa using (hzero.const_sub 1).const_mul U.val
  have hpowers : U.val^5 = (invOneSubPow ℤ 5).val := by
    simp only [U, ← Units.val_pow_eq_pow_val, invOneSubPow_eq_inv_one_sub_pow, pow_one]
  simp_rw [Finset.prod_pow]
  change Tendsto (fun N => (X : PowerSeries ℤ)*F N^5) atTop _
  rw [← hpowers]
  exact (hlim.pow 5).const_mul X
