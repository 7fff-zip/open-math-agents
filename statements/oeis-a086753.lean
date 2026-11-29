import Mathlib

/-!
# OEIS A086753: number of distinct trinomial coefficients in a slice of Pascal's tetrahedron

Source: https://oeis.org/A086753
Credit: Sudharsan Rajendiran

A086753(n) is the number of distinct entries in the `n`-th slice of Pascal's tetrahedron A046816,
i.e. the number of distinct trinomial coefficients `n!/(i! j! k!)` with `i + j + k = n` (offset 0).
Vladimir Reshetnikov conjectured (Dec 28 2021) the asymptotic `a(n) ~ (n^2 + 6n - 12)/12`.

Conventions: the slice is indexed by `(i, j)` with `i + j <= n` and `k = n - i - j`; the entries are
computed in `ℕ` (exact division). `~` is `Asymptotics.IsEquivalent` along `Filter.atTop` for
real-valued functions of `n : ℕ`, stated literally with the given right-hand side.
-/

namespace OMA.S_oeis_a086753

/-- The trinomial coefficient `n!/(i! j! (n-i-j)!)`. -/
def trinom (n i j : ℕ) : ℕ := n.factorial / (i.factorial * j.factorial * (n - i - j).factorial)

/-- A086753(n): the number of distinct entries `n!/(i! j! k!)`, `i + j + k = n`. -/
def a (n : ℕ) : ℕ :=
  ((((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 + p.2 ≤ n)).image
    (fun p => trinom n p.1 p.2)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((n : ℝ) ^ 2 + 6 * (n : ℝ) - 12) / 12) := by
  sorry

end OMA.S_oeis_a086753
