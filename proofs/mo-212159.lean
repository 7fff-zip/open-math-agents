import OMAStatements.S_mo_212159
import Mathlib

-- A constant process u_n = Z, with Z equal to 1 or 0 with probability 1/2 each, is stationary
-- (every shift leaves the path unchanged) but not ergodic. With L = 0, f v = |v 0| and g = id,
-- the averages equal Z, so they tend to 1 on {Z = 1} and to 0 on {Z = 0}; both events have
-- positive probability, so the averages cannot tend almost surely to one constant.

open MeasureTheory Filter Topology

namespace OMA.P212159

noncomputable def μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

noncomputable def u : ℤ → Bool → ℝ := fun _ ω => if ω then 1 else 0

theorem avg (ω : Bool) :
    ∀ᶠ n : ℕ in atTop, (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
      id ((fun v : Fin 1 → ℝ => |v 0|) (fun j : Fin 1 => u ((k : ℤ) - (j : ℕ)) ω)) =
      (if ω then 1 else 0) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  cases ω <;> simp [u, Finset.sum_const, Nat.card_Icc] <;> (try field_simp)

theorem lim (ω : Bool) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
      id ((fun v : Fin 1 → ℝ => |v 0|) (fun j : Fin 1 => u ((k : ℤ) - (j : ℕ)) ω)))
      atTop (𝓝 (if ω then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [avg ω] with n hn
  exact hn.symm

theorem pos (b : Bool) : μ {b} ≠ 0 := by
  cases b <;> simp [μ]

theorem of_ae {P : Bool → Prop} (h : ∀ᵐ ω ∂μ, P ω) (b : Bool) : P b := by
  by_contra hb
  exact pos b (measure_mono_null (Set.singleton_subset_iff.2 hb) (ae_iff.1 h))

end OMA.P212159

open OMA.P212159 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212159.main) := by
  intro h
  have H := @h Bool _ μ inferInstance u (fun n => measurable_of_finite _) (fun m => rfl) 0
    (fun v => |v 0|) id (fun v => abs_nonneg _) contDiff_id
  have H1 := of_ae H true
  have H0 := of_ae H false
  have e1 := tendsto_nhds_unique (lim true) H1
  have e0 := tendsto_nhds_unique (lim false) H0
  simp only [if_true, Bool.false_eq_true, if_false] at e1 e0
  rw [← e1] at e0
  norm_num at e0
