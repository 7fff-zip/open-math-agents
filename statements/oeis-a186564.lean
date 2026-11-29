import Mathlib

/-!
# OEIS A186564: (n+2) X 7 arrays over 0..2 with neighboring 3 X 3 subblocks commuting

Source: https://oeis.org/A186564
Credit: Sudharsan Rajendiran

A186564(n) (offset 1) is the number of `(n+2) X 7` arrays with entries in `0..2` such that every
`3 X 3` subblock commutes (as an integer matrix) with each of its horizontal and vertical neighbor
`3 X 3` subblocks. R. H. Hardin gave the empirical recurrence
`a(n) = 2a(n-1) - a(n-2) + 2a(n-3) - 4a(n-4) + 2a(n-5) + 2a(n-6) - 2a(n-7)` for `n > 13`, and
Colin Barker conjectured (Jan 2018) the g.f.
`x(12122 - 21627x + 11695x^2 - 19684x^3 + 45954x^4 - 30458x^5 - 31744x^6 + 15662x^7 + 14520x^8
- 3552x^9 - 10944x^10 + 16928x^12)/((1 - x)(1 - x - 2x^3 + 2x^4 - 2x^6))`.
We state both: the recurrence over `ℤ` for `n ≥ 14`, and the g.f. as a power-series identity over
`ℚ` with the denominator multiplied across, using the coefficient sequence `0, a(1), a(2), ...`
(the g.f. has the factor `x` and the offset is 1).

Conventions: an array is `v : Fin (n+2) → Fin 7 → Fin 3`. The `3 X 3` subblock at top-left corner
`(i, j)` is the integer matrix with entries `v (i + r) (j + c)`, `r, c < 3`. Its horizontal
neighbor is the subblock at `(i, j + 1)` and its vertical neighbor the one at `(i + 1, j)`
(overlapping shifts by one, the reading that reproduces `a(1) = 12122`).
-/

namespace OMA.S_oeis_a186564

/-- The entry of the array at row `r`, column `c` as an integer (`0` outside the array). -/
def ent {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (r c : ℕ) : ℤ :=
  if h : r < n + 2 ∧ c < 7 then ((v ⟨r, h.1⟩ ⟨c, h.2⟩ : ℕ) : ℤ) else 0

/-- The `3 X 3` subblock with top-left corner `(i, j)`. -/
def blk {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (i j : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ent v (i + r) (j + c)

/-- Every `3 X 3` subblock commutes with its horizontal and vertical neighbors. -/
def Good {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) : Prop :=
  (∀ i : Fin n, ∀ j : Fin 4,
      blk v i j * blk v i ((j : ℕ) + 1) = blk v i ((j : ℕ) + 1) * blk v i j) ∧
    ∀ i : Fin (n - 1), ∀ j : Fin 5,
      blk v i j * blk v ((i : ℕ) + 1) j = blk v ((i : ℕ) + 1) j * blk v i j

instance {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) : Decidable (Good v) := by
  unfold Good; infer_instance

/-- A186564(n): the number of good `(n+2) X 7` arrays over `0..2`. -/
def a (n : ℕ) : ℕ := (Finset.univ.filter fun v : Fin (n + 2) → Fin 7 → Fin 3 => Good v).card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 14 ≤ n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) - 4 * a (n - 4) + 2 * a (n - 5) +
        2 * a (n - 6) - 2 * a (n - 7)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) =
      X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 + 45954 * X ^ 4 - 30458 * X ^ 5 -
        31744 * X ^ 6 + 15662 * X ^ 7 + 14520 * X ^ 8 - 3552 * X ^ 9 - 10944 * X ^ 10 +
        16928 * X ^ 12) := by
  sorry

end OMA.S_oeis_a186564
