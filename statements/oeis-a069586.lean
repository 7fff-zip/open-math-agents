import Mathlib

/-!
# OEIS A069586: differences not attained by two perfect prime powers

Source: https://oeis.org/A069586
Credit: Sudharsan Rajendiran

A069586(n) is the smallest prime power `p^k` (`k ≥ 2`) such that there is a difference of exactly
`n` between `p^k` and some other prime power `q^m` (`m ≥ 2`), or `0` if no such `q^m` exists.
As noted by Michel Marcus (Nov 2023), the nonzero terms are sure, only the zero terms are
conjectured (Larry Reeves, 2002: any solution for those `n` exceeds `10^14`).

We state the conjecture for all zero terms among the listed data `n = 1..85`: for
`n ∈ {6, 14, 20, 25, 26, 27, 29, 31, 34, 35, 36, 42, 43, 50, 51, 52, 53, 58, 59, 62, 66, 67, 68,
69, 70, 71, 75, 78, 80, 81, 82, 83, 84, 85}` there are no two prime powers with exponent at least
`2` whose difference is `n`.

Conventions: `IsPPP x` means `x = p^k` with `p` prime and `k ≥ 2`; a difference of `n > 0` between
`x` and `y` means `x + n = y` for the smaller one `x`.
-/

namespace OMA.S_oeis_a069586

/-- `x` is a prime power with exponent at least 2. -/
def IsPPP (x : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ x = p ^ k

/-- The indices `n ≤ 85` with listed term `A069586(n) = 0`. -/
def zeros : List ℕ :=
  [6, 14, 20, 25, 26, 27, 29, 31, 34, 35, 36, 42, 43, 50, 51, 52, 53, 58, 59, 62, 66, 67, 68,
    69, 70, 71, 75, 78, 80, 81, 82, 83, 84, 85]

theorem main : ∀ n ∈ zeros, ¬ ∃ x y : ℕ, IsPPP x ∧ IsPPP y ∧ x + n = y := by
  sorry

end OMA.S_oeis_a069586
