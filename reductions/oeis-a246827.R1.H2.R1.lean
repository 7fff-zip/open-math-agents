import OMAReductions.R_oeis_a246827_R1
import Mathlib

/-!
# A246827, odd `n` divisible by `3 · 7 · 31 · 127`: the next Mersenne primes

Target: step `oeis-a246827.R1.H2`: for odd `n` with `3 · 7 · 31 · 127 ∣ n` there is `x ≥ 1` with
`σ(x)/x = 2 σ(n)/n`.

If `M = 2^(k+1) - 1` is a Mersenne prime not dividing the odd number `n`, then
`P = 2^k · M` is an even perfect number coprime to `n`, so `x = P n` has
`σ(x)/x = (σ(P)/P) (σ(n)/n) = 2 σ(n)/n`. The parent reduction used the Mersenne primes
`3, 7, 31, 127`; the next four are `8191 = 2^13 - 1`, `131071 = 2^17 - 1`, `524287 = 2^19 - 1`
and `2147483647 = 2^31 - 1`.

* `H1`: `n` is not a multiple of all eight Mersenne primes `3, 7, 31, 127, 8191, 131071, 524287,
  2147483647` (then one of them gives the perfect-number construction);
* `H2`: `n` is a multiple of all eight, the remaining hard case (any further Mersenne prime
  `2^61 - 1, 2^89 - 1, …` not dividing `n` would again settle it).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a246827_R1_H2_R1

/-- Some Mersenne prime up to `2^31 - 1` does not divide `n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → 3 * 7 * 31 * 127 ∣ n →
    ¬ (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

/-- Every Mersenne prime up to `2^31 - 1` divides `n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n →
    (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a246827_R1.H2 := by
  intro h1 h2 n hn hodd h4
  by_cases h : (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n
  · exact h2 n hn hodd h
  · exact h1 n hn hodd h4 h

end OMA.R_oeis_a246827_R1_H2_R1
