import Mathlib

/-!
# Connectedness of the space of two-sided sequences with the sup metric

Source: https://mathoverflow.net/questions/332191 (user85365, 22 May 2019).
Credit: @yhay81

Let `(X, d)` be a compact metric space and consider the two-sided sequences `X^ℤ` with the
sup metric `D₁(x, y) = sup_n d(x_n, y_n)`. The question asks for characterizations of
connectedness of `(X^ℤ, D₁)` (and of a second, shift-invariant metric `D₂`) in terms of `X`.

Stated here is the characterization for the sup metric `D₁` only: `(X^ℤ, D₁)` is connected if
and only if `X` is connected. Since `X` is compact, every sequence is bounded, so `(X^ℤ, D₁)` is
the space `ℤ →ᵇ X` of bounded functions on the discrete space `ℤ` with its uniform metric.
Nothing is claimed about the metric `D₂`.
-/

open scoped BoundedContinuousFunction

namespace OMA.S_mo_332191

/-- For a compact metric space `X`, the space of two-sided sequences in `X` with the sup metric
is connected if and only if `X` is connected. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X],
      ConnectedSpace (ℤ →ᵇ X) ↔ ConnectedSpace X := by
  sorry

end OMA.S_mo_332191
