import Mathlib

/-!
# OEIS A304525: star chromatic indices of complete graphs

Source: https://oeis.org/A304525
Credit: Sudharsan Rajendiran

A304525(n) is the star chromatic index of the complete graph `K_n` (offset 1): the minimum number of
colors in an edge coloring of `K_n` such that adjacent edges receive different colors and every path and
every cycle on four edges uses at least three different colors. Dvořák, Mohar and Šámal conjectured that
the star chromatic index of `K_n` is linear in `n`; we state this as `a(n) = O(n)`, i.e. there is a
constant `C` with `a(n) ≤ C n` for all `n` (the lower bound `a(n) ≥ n - 1` is trivial).

Conventions: the vertices of `K_n` are `Fin n`; an edge coloring with `k` colors is a function
`c : Fin n → Fin n → ℕ` with `c u v = c v u` and `c u v < k` for `u ≠ v` (diagonal values unused).
Proper: two distinct edges `uv`, `uw` at a common vertex get different colors. A path on four edges is an
injective `w : Fin 5 → Fin n`; a cycle on four edges is `w` with `w 0, w 1, w 2, w 3` distinct and
`w 4 = w 0`; the colors of the edges `w i w (i+1)`, `i < 4`, must take at least three values.
-/

namespace OMA.S_oeis_a304525

/-- `c` is a star edge coloring of `K_n` with colors below `k`. -/
def IsStarColoring (n k : ℕ) (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, c u v = c v u) ∧ (∀ u v, u ≠ v → c u v < k) ∧
  (∀ u v w, u ≠ v → u ≠ w → v ≠ w → c u v ≠ c u w) ∧
  (∀ w : Fin 5 → Fin n,
    (Function.Injective w ∨
      (Function.Injective (fun i : Fin 4 => w i.castSucc) ∧ w 4 = w 0)) →
    3 ≤ (Finset.univ.image (fun i : Fin 4 => c (w i.castSucc) (w i.succ))).card)

/-- A304525(n): the star chromatic index of `K_n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : Fin n → Fin n → ℕ, IsStarColoring n k c}

theorem main : ∃ C : ℝ, ∀ n : ℕ, (a n : ℝ) ≤ C * n := by
  sorry

end OMA.S_oeis_a304525
