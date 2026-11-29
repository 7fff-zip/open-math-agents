import Mathlib

/-!
# A215010: equiangular polygons with integer sides in arithmetic progression

Source: https://oeis.org/A215010 (comment in the entry). Credit: @mjkang-estrella

A215010 lists the two primitive simple convex hexagons with equal interior angles whose
integer side lengths, read counterclockwise, are `t + m*d` with `m` running through a
permutation of `0, 1, ..., 5` (for instance `(1, 6, 2, 4, 3, 5)` with `t = d = 1`). The entry
states the conjecture: hexagons are the only simple convex polygons with equal interior
angles with such property (integer side lengths forming an arithmetic progression).

Encoding. A convex polygon with `n ≥ 3` sides and equal interior angles has all exterior
angles equal to `2π/n`. Traversed counterclockwise and rotated so that its first side points
along the positive real axis, its `k`-th side (`k = 0, ..., n-1`) is the vector
`s k * exp(2πik/n)` in the complex plane, where `s k > 0` is its length; the polygon closes
up exactly when these vectors sum to `0`. Conversely, positive lengths `s` whose side vectors
sum to `0` give a closed polygon turning by `2π/n` at every vertex, which is simple and
convex with all interior angles equal to `(n-2)π/n`. So such polygons with side lengths `s`
(in counterclockwise order) are exactly the `s : Fin n → ℕ` with `s k > 0` and
`∑ k, s k * exp(2πik/n) = 0`.

The side lengths form an arithmetic progression when, as a list in some order, they are
`t, t + d, ..., t + (n-1)d`: there is a permutation `σ` of `Fin n` with `s k = t + σ k * d`
(the order around the polygon is arbitrary, as in the entry's `t + m*d`). The common
difference is required to be positive (`d > 0`, as in all the entry's solutions): with `d = 0`
every regular polygon would qualify and the statement would fail for trivial reasons. The
first term `t` is positive because side lengths are positive.

`main` states the conjecture: every such polygon is a hexagon (`n = 6`).
-/

namespace OMA.S_oeis_a215010

/-- The side lengths `s` (in counterclockwise order) close up into a polygon with all
exterior angles equal to `2π/n`: the side vectors `s k * exp(2πik/n)` sum to zero. -/
def ClosesEquiangular (n : ℕ) (s : Fin n → ℕ) : Prop :=
  ∑ k : Fin n, (s k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / n) = 0

/-- The values `s 0, ..., s (n-1)` are, in some order, the terms `t, t + d, ..., t + (n-1)d`
of an arithmetic progression with positive first term and positive common difference. -/
def IsArithProgPerm (n : ℕ) (s : Fin n → ℕ) : Prop :=
  ∃ t d : ℕ, 0 < t ∧ 0 < d ∧ ∃ σ : Equiv.Perm (Fin n), ∀ k, s k = t + (σ k : ℕ) * d

/-- The conjecture in OEIS A215010: hexagons are the only simple convex polygons with equal
interior angles whose integer side lengths form an arithmetic progression. -/
theorem main : ∀ (n : ℕ) (s : Fin n → ℕ), 3 ≤ n → (∀ k, 0 < s k) →
    ClosesEquiangular n s → IsArithProgPerm n s → n = 6 := by
  sorry

end OMA.S_oeis_a215010
