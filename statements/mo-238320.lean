import Mathlib

/-!
# Is this function Q periodic

Source: https://mathoverflow.net/questions/238320
Credit: @Aryan-Poonacha

The question takes a function `f` decreasing exponentially at infinity, the Fourier series
`F(x) = ∑_{n ≥ 1} f(n) e^{2 i π n x}`, and
`G(x) = ∑_{q ≥ 1} ∑_{a = 0}^{q - 1} F(x + a / q)`,
and asks whether `G` is `ℚ` periodic, that is `G(x + r) = G(x)` for every real `x` and every
rational `r`.

Translation choices.
* `f` is complex valued on the positive integers; it is a function `ℕ → ℂ` of which only the
  values at `n ≥ 1` are used. Decreasing exponentially at infinity is read in the standard way:
  `‖f n‖ ≤ C e^{-a n}` for all `n`, for some constants `C` and `a > 0`.
* The sums are written with `tsum`, the outer index shifted so that `q + 1` runs over `q ≥ 1`
  and `n + 1` over `n ≥ 1`; the inner sum over `a` is the finite sum over `0 ≤ a ≤ q`.
* `main` is the assertion that `G` is `ℚ` periodic for every such `f`.
-/

namespace OMA.S_mo_238320

open Real

/-- `f` decreases exponentially at infinity: `‖f n‖ ≤ C e^{-a n}` for some `C` and `a > 0`. -/
def ExpDecay (f : ℕ → ℂ) : Prop :=
  ∃ C a : ℝ, 0 < a ∧ ∀ n : ℕ, ‖f n‖ ≤ C * Real.exp (-a * n)

/-- `F(x) = ∑_{n ≥ 1} f(n) e^{2 i π n x}`. -/
noncomputable def F (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, f (n + 1) * Complex.exp (2 * π * Complex.I * ((n + 1 : ℕ) : ℂ) * (x : ℂ))

/-- `G(x) = ∑_{q ≥ 1} ∑_{a = 0}^{q - 1} F(x + a / q)`. -/
noncomputable def G (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' q : ℕ, ∑ a ∈ Finset.range (q + 1), F f (x + (a : ℝ) / ((q + 1 : ℕ) : ℝ))

theorem main : ∀ f : ℕ → ℂ, ExpDecay f → ∀ (r : ℚ) (x : ℝ), G f (x + r) = G f x := by
  sorry

end OMA.S_mo_238320
