import OMAStatements.S_mo_285498

open OMA.S_mo_285498

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_285498.main := by
  intro d k _ p₀ p₁ _ _ _ _ f _ rule _
  unfold errorProb
  simp only [div_eq_mul_inv]
  gcongr
  rename_i x
  change (if decide (p₀ x ≤ p₁ x) = true then p₀ x else p₁ x) ≤
    (if rule (f x) = true then p₀ x else p₁ x)
  by_cases h : p₀ x ≤ p₁ x
  · cases rule (f x) <;> simp [h]
  · have h' := le_of_not_ge h
    cases rule (f x) <;> simp [h, h']
