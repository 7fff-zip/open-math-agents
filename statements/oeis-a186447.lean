import Mathlib

/-!
# OEIS A186447: a(n) = a(floor(n/3) + a(n-1) floor(n/4)) XOR a(floor(n/2))

Source: https://oeis.org/A186447
Credit: Sudharsan Rajendiran

A186447 is the binary sequence with `a(0) = a(1) = 1` and, for `n ≥ 2`,
`a(n) = a(floor(n/3) + a(n-1) floor(n/4)) XOR a(floor(n/2))`. Ben Branman conjectured (Feb 2011)
that all finite binary words appear in the sequence infinitely many times.

Conventions: bits are `Bool` (`true` = 1); `tbl n` is the list `[a(0), ..., a(n + 1)]`, built by
structural recursion (the index `floor(n/3) + a(n-1) floor(n/4)` is always `< n`); a word
`w : List Bool` appears at position `i` if `a(i + j) = w[j]` for all `j < w.length`, and appearing
infinitely many times means the set of such positions `i` is infinite.
-/

namespace OMA.S_oeis_a186447

/-- The next term `a(n)` computed from the list `L = [a(0), ..., a(n - 1)]` (for `n ≥ 2`). -/
def step (n : ℕ) (L : List Bool) : Bool :=
  xor (L.getD (n / 3 + (if L.getD (n - 1) false then n / 4 else 0)) false) (L.getD (n / 2) false)

/-- `tbl n = [a(0), ..., a(n + 1)]`. -/
def tbl : ℕ → List Bool
  | 0 => [true, true]
  | k + 1 => tbl k ++ [step (k + 2) (tbl k)]

/-- A186447(n), as a `Bool`. -/
def a (n : ℕ) : Bool := (tbl n).getD n false

theorem main :
    ∀ w : List Bool, Set.Infinite {i : ℕ | ∀ j : Fin w.length, a (i + j) = w.get j} := by
  sorry

end OMA.S_oeis_a186447
