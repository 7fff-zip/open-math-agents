import Mathlib

/-!
# OEIS A082892: a(n) = floor(2*n/log(A000230(n)))

Source: https://oeis.org/A082892
Credit: Sudharsan Rajendiran

A082892(n) = floor(2n / log(A000230(n))) for `n ≥ 1`, where A000230(n) is the smallest prime `p`
such that the next prime after `p` is `p + 2n`. The entry says that observation supports the
conjecture that the limit superior of this quotient is infinite. Since every term is a finite
natural number, this is equivalent to the sequence being unbounded, which we state.

Conventions: `gapStart n` is the least prime `p` with `p + 2n` prime and no prime strictly between
`p` and `p + 2n`. If no such prime exists (OEIS uses -1), `sInf` of the empty set gives the junk
value `0`, `Real.log 0 = 0`, and the quotient is `0`, which does not affect unboundedness.
-/

namespace OMA.S_oeis_a082892

/-- A000230(n) for `n ≥ 1`: the smallest prime `p` followed by a prime gap of exactly `2n`. -/
noncomputable def gapStart (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p + 2 * n).Prime ∧ ∀ m : ℕ, p < m → m < p + 2 * n → ¬ m.Prime}

/-- A082892(n) = floor(2n / log(A000230(n))). -/
noncomputable def a (n : ℕ) : ℕ := ⌊(2 * (n : ℝ)) / Real.log (gapStart n)⌋₊

theorem main : ∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧ M < a n := by
  sorry

end OMA.S_oeis_a082892
