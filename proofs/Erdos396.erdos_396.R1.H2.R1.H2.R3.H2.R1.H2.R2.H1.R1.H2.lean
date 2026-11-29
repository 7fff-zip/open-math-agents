import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2
  intro c hc
  generalize hAdef : 54 * c = A
  have hA : 1 ≤ A := by omega
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (A : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < x := Filter.eventually_gt_atTop 1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨⌈x0⌉₊, fun X hX => ?_⟩
  have hXr : x0 ≤ (X : ℝ) := Nat.ceil_le.mp hX
  obtain ⟨hpi, hlog, hgt⟩ := hx0 X hXr
  rw [Nat.floor_natCast] at hpi
  have hcard : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  have hlogpos : 0 < Real.log X := Real.log_pos hgt
  have hXpos : (0 : ℝ) ≤ X := by positivity
  have key : (A : ℝ) * (Nat.primeCounting X : ℝ) ≤ X := by
    have e1 : (A : ℝ) * (Nat.primeCounting X : ℝ) ≤ A * ((Real.log 4 + 1) * X / Real.log X) :=
      mul_le_mul_of_nonneg_left hpi (by positivity)
    have e2 : (A : ℝ) * ((Real.log 4 + 1) * X / Real.log X) ≤ X := by
      rw [← mul_div_assoc, div_le_iff₀ hlogpos]
      nlinarith [mul_le_mul_of_nonneg_left hlog hXpos]
    linarith
  have key' : A * Nat.primeCounting X ≤ X := by exact_mod_cast key
  calc A * ((Finset.range X).filter Nat.Prime).card ≤ A * Nat.primeCounting X :=
        Nat.mul_le_mul_left _ hcard
    _ ≤ X := key'

end ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2 := ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H2.leaf
