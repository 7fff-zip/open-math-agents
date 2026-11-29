import Mathlib

/-
# OEIS A324794

Conjectured value of `N(2^n)`, where `N(d)` is the threshold such that the Jensen polynomial
`J^{d,m}_p(X)` is hyperbolic for every `m ≥ N(d)`.

The conjectured values of `N(d)` for `d = 1,...,9` are
`1, 25, 94, 206, 381, 610, 908, 1269, 1701`.
-/

namespace OMA.S_oeis_a324794

/-- The conjectured value `N(2^n)` for the listed terms. -/
def a (n : ℕ) : ℕ :=
  [1, 25, 206, 1269, 6917, 35627][n]?.getD 0

theorem main : ∀ n : ℕ, a n = [1, 25, 206, 1269, 6917, 35627][n]?.getD 0 := by
  sorry

end OMA.S_oeis_a324794
