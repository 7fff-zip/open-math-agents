import Mathlib

/-!
# OEIS A293881: linear chord diagrams with n chords and minimal chord length k

Source: https://oeis.org/A293881
Credit: Sudharsan Rajendiran

A293881 is the triangle `T(n, k)` of the number of linear chord diagrams having `n` chords and
minimal chord length `k` (or `k = 0` if `n = 0`). Vaclav Kotesovec conjectured (Oct 25 2017) that
column `k > 0` is asymptotic to `(exp(-k+1) - exp(-k)) * 2^(n + 1/2) * n^n / exp(n)`. We state this
for every fixed `k ≥ 1` as `n → ∞`.

Conventions: a linear chord diagram with `n` chords is a perfect matching of the points
`0, 1, ..., 2n - 1` on a line, encoded as a fixed-point-free involution `f : Fin (2n) → Fin (2n)`;
the length of the chord `{i, f i}` is `|f i - i|`, and the minimal chord length is the least such
length. `2^(n + 1/2)` is a real power.
-/

namespace OMA.S_oeis_a293881

/-- `T(n, k)` for `n ≥ 1`: the number of perfect matchings of `Fin (2n)` (fixed-point-free
involutions) whose minimal chord length is `k`. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin (2 * n) → Fin (2 * n) =>
    (∀ i, f (f i) = i ∧ f i ≠ i) ∧
      (∀ i, k ≤ Nat.dist (f i : ℕ) (i : ℕ)) ∧ ∃ i, Nat.dist (f i : ℕ) (i : ℕ) = k)).card

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (T n k : ℝ))
        (fun n : ℕ => (Real.exp (-(k : ℝ) + 1) - Real.exp (-(k : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n / Real.exp (n : ℝ)) := by
  sorry

end OMA.S_oeis_a293881
