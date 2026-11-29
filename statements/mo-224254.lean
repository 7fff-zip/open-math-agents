import Mathlib

/-!
# An error bound for the twin prime counting function

Source: https://mathoverflow.net/questions/224254
Credit: @jarrettbranch

Let `Π` be the twin prime constant, `π_2(n)` the twin prime counting function and
`t(n) = |π_2(n) - 2Π ∫_2^n dx / ln(x)^2|`. The question asks whether it is consistent with the data
that *for `n > 100` we have `t(n) < ln(n+2)^2 √(n+2)`*.

Conventions:
* `Π = ∏_{p ≥ 3 prime} (1 - 1/(p-1)^2)`, as a `tprod` over the odd primes.
* `π_2(n)` counts the primes `p ≤ n` with `p + 2` prime; `n` ranges over the integers.
* `main` states the bound for all integers `n > 100`.
-/

namespace OMA.S_mo_224254

/-- The twin prime constant. -/
noncomputable def twinConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 3 ≤ p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The twin prime counting function. -/
def pi2 (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (p + 2).Prime).card

/-- The bound of mo-224254. -/
theorem main : ∀ n : ℕ, 100 < n →
    |(pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2| <
      Real.log (n + 2) ^ 2 * Real.sqrt (n + 2) := by
  sorry

end OMA.S_mo_224254
