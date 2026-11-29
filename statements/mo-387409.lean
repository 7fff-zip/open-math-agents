import Mathlib

/-! MathOverflow 387409, Brendan McKay. Exact conditional variance for n+1
independent hypergeometric draws, expressed using univariate coefficients. -/
namespace OMA.S_mo_387409

noncomputable def mass (M N m : ℕ) (i : Fin (m+1)) : ℝ :=
  (N.choose i.val : ℝ) * ((M-N).choose (m-i.val) : ℝ) / (M.choose m : ℝ)

/-- Unnormalized conditional moment on the event that the sum equals s. -/
noncomputable def raw (M N m n s q : ℕ) : ℝ :=
  ∑ x : Fin (n+1) → Fin (m+1), if (∑ j, (x j).val) = s then
    ((x 0).val : ℝ)^q * ∏ j, mass M N m (x j) else 0

noncomputable def series (M N m q : ℕ) : PowerSeries ℝ :=
  ∑ i : Fin (m+1), PowerSeries.monomial i.val ((i.val : ℝ)^q * mass M N m i)

theorem main : ∀ (M N m n s : ℕ), N ≤ M → m ≤ M → 0 < raw M N m n s 0 →
    let c := fun q => PowerSeries.coeff s (series M N m q * (series M N m 0)^n)
    raw M N m n s 2 / raw M N m n s 0 -
      (raw M N m n s 1 / raw M N m n s 0)^2 =
    c 2 / c 0 - (c 1 / c 0)^2 := by sorry

end OMA.S_mo_387409
