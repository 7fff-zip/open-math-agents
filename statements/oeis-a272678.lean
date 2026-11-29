import Mathlib

/-!
# OEIS A272678: smallest m whose smallest square prefix-extension has n more digits

Source: https://oeis.org/A272678
Credit: Sudharsan Rajendiran

A018796(m) is the smallest square whose decimal expansion begins with `m`, A272677(m) is the
number of digits of A018796(m) minus the number of digits of `m`, and A272678(n) (offset 0) is
the smallest `m` with A272677(m) = n. It is known that `a(n) ≥ 25 * 10^(n-3)`. Chai Wah Wu
conjectured (May 21 2016) that `a(n) / (25 * 10^(n-3)) → 1` as `n → ∞`; this is what we state.

Conventions: a natural number `s` begins with `m` iff `m * 10^j ≤ s < (m + 1) * 10^j` for some
`j` (for `m ≥ 1` this says the decimal digits of `m` are a prefix of those of `s`; for `m = 0`
it gives A018796(0) = 0). The number of digits is `(Nat.digits 10 x).length` (for `x = 0` this is
`0` instead of `1`, which does not affect A272677(0) = 0). Both minima are `sInf`; the power
`10^(n-3)` is a real `zpow`.
-/

namespace OMA.S_oeis_a272678

/-- A018796(m): the smallest square beginning with `m`. -/
noncomputable def smallestSquare (m : ℕ) : ℕ :=
  sInf {s : ℕ | IsSquare s ∧ ∃ j : ℕ, m * 10 ^ j ≤ s ∧ s < (m + 1) * 10 ^ j}

/-- A272677(m): the number of digits of A018796(m) minus the number of digits of `m`. -/
noncomputable def extraDigits (m : ℕ) : ℕ :=
  (Nat.digits 10 (smallestSquare m)).length - (Nat.digits 10 m).length

/-- A272678(n): the smallest `m` with A272677(m) = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | extraDigits m = n}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (25 * (10 : ℝ) ^ ((n : ℤ) - 3)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a272678
