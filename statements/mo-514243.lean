import Mathlib

/-!
# Splitting Pascal's triangle (without the 1's) by a straight line into equal sums

Source: https://mathoverflow.net/questions/514243
Credit: @petepp2

Consider Pascal's triangle with `n` rows, without the `1`s, each number placed at a vertex of the
usual triangular arrangement. Does there exist an `n` such that it can be divided by a straight line
not passing through any vertex into two regions of equal sums? The poser believes it cannot be
done.

Conventions. The entries kept are `C(r, k)` with `1 ≤ k ≤ r - 1`; the `n` rows without `1`s are
the rows `r = 2, …, n + 1` (for `n = 5` the total is `114 = 58 + 56`, as in the source's example).
The entry `C(r, k)` sits at the point `(k - r/2, -(√3/2) r)` of the plane; this is the image of
`(r, k) ∈ ℝ²` under an invertible affine map, which maps lines to lines. So a line is
`{(r, k) : a r + b k = c}` in the coordinates `(r, k)`, and the two regions are `a r + b k < c` and
`a r + b k > c`. (Degenerate choices `a = b = 0` put every entry on one side and never balance.)

We state the expected negative answer.
-/

namespace OMA.S_mo_514243

/-- The positions `(r, k)` of the entries of the first `n` rows of Pascal's triangle without `1`s. -/
def cells (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 (n + 1) ×ˢ Finset.range (n + 1)).filter fun q => 1 ≤ q.2 ∧ q.2 < q.1

/-- MathOverflow 514243: no line avoiding all entries splits the first `n` rows of Pascal's
triangle without `1`s into two parts with equal sums. -/
theorem main : ¬ ∃ n : ℕ, 1 ≤ n ∧ ∃ a b c : ℝ,
    (∀ q ∈ cells n, a * q.1 + b * q.2 ≠ c) ∧
    ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) =
      ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0) := by
  sorry

end OMA.S_mo_514243
