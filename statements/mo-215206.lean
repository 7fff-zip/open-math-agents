import Mathlib

/-!
# One-dimensional 1-Lipschitz functions with a fixed value at the origin
The question counts integer-valued 1-Lipschitz functions on an integer grid with
f(0,0) fixed, and remarks that in one dimension, on {0, ..., m}, the number of such
functions is 3^m (each step f(x+1) - f(x) lies in {-1, 0, 1}). Formalizes exactly
that one-dimensional count with f(0) = 0: the set of f : {0,...,m} -> Z with f 0 = 0
and |f x - f y| <= |x - y| for all x, y has exactly 3^m elements. This is not the
asked-for two-dimensional upper bound.

Source: https://mathoverflow.net/questions/215206
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_215206

theorem main : ∀ m : ℕ,
    {f : Fin (m + 1) → ℤ | f 0 = 0 ∧ ∀ x y : Fin (m + 1), |f x - f y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)|}.ncard
      = 3 ^ m := by sorry

end OMA.S_mo_215206
