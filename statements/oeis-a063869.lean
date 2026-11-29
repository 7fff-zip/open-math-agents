import Mathlib

/-!
# A063869: least k such that sigma(k) = m^n for some m > 1

Source: https://oeis.org/A063869
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the least `k` such that `sigma(k) = m^n`
for some `m > 1`, where `sigma` is the sum-of-divisors function.

Conjecture (verbatim in the entry): "The Nagell-Ljunggren conjecture
implies that sigma(x) is never 3^n for n > 1." `main` states that
implied claim: no `x` has `sigma(x) = 3 ^ n` with `n > 1`.

## Encoding

* `ArithmeticFunction.sigma 1 x` is the sum of the positive divisors
  of `x`; for `x = 0` it is `0`, which is not a power of `3`, so no
  hypothesis on `x` is needed.
-/

namespace OMA.S_oeis_a063869

/-- The claim in A063869 implied by the Nagell-Ljunggren conjecture:
`sigma(x)` is never `3 ^ n` for `n > 1`. -/
theorem main :
    ¬ ∃ x n : ℕ, 1 < n ∧ ArithmeticFunction.sigma 1 x = 3 ^ n := by
  sorry

end OMA.S_oeis_a063869
