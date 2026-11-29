import Mathlib

/-!
# OEIS A351261: largest term on the arithmetic-derivative path to 0

Source: https://oeis.org/A351261
Credit: Sudharsan Rajendiran

A351255 lists (in a particular order) the positive integers whose `k`-th arithmetic derivative is `0`
for some `k > 0`, and A351261(n) is the largest term encountered on the path to `0` when iterating
`x -> x'` from `x = A351255(n)`. Antti Karttunen observed that the ratio `a(n)/A351255(n)` keeps
attaining new records (about `42352.79` at `n = 104776`) and conjectured that this ratio is not
bounded from above.

Conventions: the arithmetic derivative (A003415) is `x' = Sum_(p | x) v_p(x) * (x / p)` (so
`0' = 1' = 0` and `p' = 1` for primes). Since A351255 is a permutation of the set of such positive
integers, the conjecture is that `pathMax x / x` is unbounded over all positive `x` whose path
reaches `0`, stated as: for every real `C` there is such an `x` with `C * x < pathMax x`. Here
`pathMax x` is the largest of `x, x', x'', ...` (the starting value included, as in the data, e.g.
`a(1) = 1`).
-/

namespace OMA.S_oeis_a351261

/-- The arithmetic derivative of a natural number (A003415). -/
def ad (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The `k`-th arithmetic derivative of `x` is `0` for some `k > 0`. -/
def ReachesZero (x : ℕ) : Prop :=
  ∃ k, 0 < k ∧ ad^[k] x = 0

/-- The largest term on the path `x, x', x'', ...` (A351079 on numbers that reach `0`). -/
noncomputable def pathMax (x : ℕ) : ℕ :=
  sSup (Set.range fun k => ad^[k] x)

theorem main :
    ∀ C : ℝ, ∃ x : ℕ, 1 ≤ x ∧ ReachesZero x ∧ C * (x : ℝ) < (pathMax x : ℝ) := by
  sorry

end OMA.S_oeis_a351261
