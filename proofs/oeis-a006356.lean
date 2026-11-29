import OMAStatements.S_oeis_a006356
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

-- First disproof: @eliayousf (#25977). Lean statement: @Assassino9931 (#19428).
open OMA.S_oeis_a006356 PowerSeries Filter Asymptotics in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006356.main) := by
  intro h
  have h0 : glassPolynomial 0 (-1) = 1 := by
    ext n
    cases n <;> simp [glassPolynomial, coeff_one]
  have h1 : glassPolynomial 1 1 = 1 - (X : PowerSeries ℚ) := by
    ext n
    rcases n with _ | _ | n <;> simp [glassPolynomial, coeff_one, coeff_X]
  have hi := (PowerSeries.inv_eq_iff_mul_eq_one (by simp : (1 - (X : PowerSeries ℚ)).constantCoeff ≠ 0)).2
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  have hg : growthRate 1 = 1 := by norm_num [growthRate, Real.cos_pi_div_three]
  obtain ⟨z, hz, hlt, _⟩ := h 1 (by decide)
  have he : IsEquivalent atTop (fun _ : ℕ => (1 : ℝ)) (fun _ => z) := by
    simpa [glassSequence, h0, h1, hi, hg] using hz
  exact (ne_of_lt hlt) (tendsto_nhds_unique tendsto_const_nhds he.tendsto_const)
