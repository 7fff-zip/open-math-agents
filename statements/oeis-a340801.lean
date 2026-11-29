import Mathlib

/-!
# A Collatz-like map with squaring at odd primes (OEIS A340801)

Source: https://oeis.org/A340801
Credit: @jarrettbranch

A340801 is the map `f(n) = n^2 - 2` if `n` is an odd prime, `f(n) = n/2` if `n` is even, and
`f(n) = n - 1` otherwise. The comments state: *Conjecture 2: An integer n eventually reaches 1 when
map f is applied to n repeatedly.* (Conjecture 1, that the iterates are distinct, concerns the
trajectory before it reaches `1`, after which `f(1) = 0` is fixed; it is not formalized.)

Conventions:
* `n > 1`; `main` states Conjecture 2.
-/

namespace OMA.S_oeis_a340801

/-- The map of A340801. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else if n.Prime then n ^ 2 - 2 else n - 1

/-- Conjecture 2 of A340801: every `n > 1` eventually reaches `1`. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ i : ℕ, f^[i] n = 1 := by
  sorry

end OMA.S_oeis_a340801
