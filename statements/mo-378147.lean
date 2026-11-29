import Mathlib

/-!
# Restricted divisor summatory function

Source: https://mathoverflow.net/questions/378147

Credit: @max-otc

Claim: with D_m(n) the number of divisors d > 1 of n with d ≡ 1 mod m, and
a_n = 1 + ∑_{0 ≤ j < n} D_{2j+1}(n-j), the sequence a_n tends to infinity.
Conventions: n ranges over ℕ, and j < n so n - j ≥ 1 and there is no truncation. Congruence is d % m = 1 % m.
Not stated here: the numerical conjecture a_n ≥ ⌊log n⌋ - 1 (a side remark, not the main question).
-/

namespace OMA.S_mo_378147

/-- `D m n` is the number of divisors `d > 1` of `n` with `d ≡ 1 (mod m)`. -/
def D (m n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => 1 < d ∧ d % m = 1 % m)).card

/-- `a n = 1 + ∑_{0 ≤ j < n} D_{2j+1}(n-j)`. -/
def a (n : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range n, D (2 * j + 1) (n - j)

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_378147
