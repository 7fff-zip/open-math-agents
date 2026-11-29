import Mathlib

/-!
# Can finitely many derivative evaluations certify a contraction?

Source: https://mathoverflow.net/questions/134165

The question asks about numerical evaluations of a self-map of a compact
Euclidean domain. Even on the unit interval, the values and derivatives at
any finite set of test points can agree with the constant zero contraction,
while the tested smooth self-map is not even 1-Lipschitz.
-/

open scoped ContDiff

namespace OMA.S_mo_134165

theorem main :
    ∀ samples : Finset ℝ, ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (∀ x ∈ samples, f x = 0 ∧ HasDerivAt f 0 x) ∧
      ¬ LipschitzOnWith 1 f (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_134165
