import Mathlib

/-!
# Numbers with σ(σ(n)) = 3σ(n) (OEIS A326181)

Source: https://oeis.org/A326181
Credit: @jarrettbranch

A326181 lists the numbers `n` with `σ(σ(n)) = 3σ(n)`, i.e. `σ(n)` is a triperfect number. The
comments: *If, as conjectured, A005820 has 6 terms, then this sequence is finite and has 756 terms.*

Conventions:
* `σ = σ_1`, the sum of divisors; `n ≥ 1`.
* `main` states that the sequence is finite.
-/

namespace OMA.S_oeis_a326181

/-- A326181 is finite. -/
theorem main : {n : ℕ | 0 < n ∧ ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =
    3 * ArithmeticFunction.sigma 1 n}.Finite := by
  sorry

end OMA.S_oeis_a326181
