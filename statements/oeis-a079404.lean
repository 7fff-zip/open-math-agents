import Mathlib

/-!
# OEIS A079404: minimal 2-adic valuation of denominators of double harmonic sums over a dyadic block

Source: https://oeis.org/A079404
Credit: Sudharsan Rajendiran

Let `S(m) = Sum_{1 <= k < l <= m} 1/(k l)` be the `m`-th partial sum of the double harmonic series
and `G(n) = {2^(n-1), ..., 2^n - 1}`. A079404(n) (offset 2) is the exponent of the smallest power
of 2 dividing a denominator of `S(m)` for `m` in `G(n)` (the entry notes this minimum is attained at a
unique `m(n)`). It is conjectured that the sequence goes to positive infinity.

Conventions: `S(m)` is a rational number in lowest terms, its denominator is `(S m).den`, and
`a(n)` is the minimum over `m` in `G(n)` of `padicValNat 2 (S m).den`, written as an `sInf`
of a nonempty finite set of naturals. The conjecture is `a(n) → ∞`, i.e. `Tendsto a atTop atTop`.
-/

namespace OMA.S_oeis_a079404

/-- `S(m) = Sum_{1 <= k < l <= m} 1/(k l)`. -/
def S (m : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ico 1 l, (1 : ℚ) / ((k : ℚ) * (l : ℚ))

/-- A079404(n): the least 2-adic valuation of the denominator of `S(m)`, `2^(n-1) <= m <= 2^n - 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1), v = padicValNat 2 (S m).den}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a079404
