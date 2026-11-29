import Mathlib

/-!
# A069160: primes in the interval (n^2, n^2 + pi(n))

Source: https://oeis.org/A069160
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the number of primes `p` with
`n^2 < p < n^2 + pi(n)`, where `pi(n)` counts the primes `< n`.

Conjecture (verbatim in the entry, Legendre's conjecture): "A more
restrictive version of the conjecture that there is always a prime
between n^2 and (n+1)^2." The present sequence counts primes in a
subinterval of `(n^2, (n+1)^2)`, so `a(n) ≥ 1` would sharpen Legendre's
conjecture. `main` states Legendre's conjecture itself.

## Encoding

* `1 ≤ n`: for `n = 0` the interval `(0, 1)` contains no prime.
-/

namespace OMA.S_oeis_a069160

/-- Legendre's conjecture: for every `n ≥ 1` there is a prime `p` with
`n^2 < p < (n+1)^2`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a069160
