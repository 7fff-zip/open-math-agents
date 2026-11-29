import Mathlib

/-!
# OEIS A338186: Expansion of g.f. 2(1-3x-6x^2)/((1-x)^2(1-9x))

Source: https://oeis.org/A338186
Credit: Sudharsan Rajendiran

A338186 is defined by its g.f. `2(1 - 3x - 6x^2)/((1 - x)^2 (1 - 9x))` (offset 0). The entry notes
that the locally small terms `4^k` of A322469 occur at the positions `A338186(k)` (verified for
`k = 0..9`, and probably in general; cf. the conjectures in A322469). We state the general claim:
for every `k`, `A322469(A338186(k)) = 4^k`.

A322469 (offset 1) is the flattened irregular table whose row `i ≥ 1` starts with `4i - 1`; while
the current term `c` is divisible by 3, the next two terms are `c/3` and `2c/3`, and the current
term becomes `2c/3`. The row ends when the current term is not divisible by 3.

Conventions: `rowAux fuel c` runs the while loop with a fuel bound (fuel `4i` is far more than the
number of loop iterations, which is the 3-adic valuation of `4i - 1`). Since every row is nonempty,
the first `n` rows contain at least `n` terms, so `A322469(n)` is the `(n-1)`-th (0-indexed) entry
of the concatenation of rows `1..n`. A338186 is pinned down by the g.f. identity over `ℚ` with the
denominator multiplied across: any `a` satisfying it is A338186.
-/

namespace OMA.S_oeis_a338186

/-- The while loop of A322469: while the current term `c` is divisible by 3, emit `c/3` and
`2c/3` and continue with `2c/3` (with a fuel bound). -/
def rowAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c => if 3 ∣ c then c / 3 :: 2 * c / 3 :: rowAux fuel (2 * c / 3) else []

/-- Row `i ≥ 1` of the irregular table A322469: it starts with `4i - 1`, then the loop terms. -/
def row (i : ℕ) : List ℕ := (4 * i - 1) :: rowAux (4 * i) (4 * i - 1)

/-- A322469(n) for `n ≥ 1`: the `n`-th term of the concatenation of the rows `1, 2, 3, ...`. -/
def A322469 (n : ℕ) : ℕ :=
  ((List.range n).flatMap fun i => row (i + 1)).getD (n - 1) 0

open PowerSeries in
/-- For any `a` whose g.f. is `2(1-3x-6x^2)/((1-x)^2(1-9x))` (i.e. `a` = A338186), the term of
A322469 at position `a k` is `4^k`, for every `k`. -/
theorem main :
    ∀ a : ℕ → ℕ, (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 - 9 * X)) =
      2 * (1 - 3 * X - 6 * X ^ 2) → ∀ k : ℕ, A322469 (a k) = 4 ^ k := by
  sorry

end OMA.S_oeis_a338186
