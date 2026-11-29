import Mathlib

/-!
# Could a Fermat prime divide an odd perfect number?

Source: https://math.stackexchange.com/questions/2960850
Credit: @jarrettbranch

A Fermat number is `F_n = 2^{2^n} + 1`; an odd perfect number is an odd `N` with `σ(N) = 2N`. The
question: *Could a Fermat prime divide an odd perfect number?* (It is unknown already for `5`.)

Conventions:
* Fermat primes are the primes of the form `2^{2^n} + 1`, `n ≥ 0`.
* `main` states the negative answer: no Fermat prime divides an odd perfect number. A disproof
  gives an odd perfect number divisible by a Fermat prime.
-/

namespace OMA.S_mse_2960850

/-- No Fermat prime divides an odd perfect number. -/
theorem main : ∀ n N : ℕ, (2 ^ 2 ^ n + 1).Prime → Odd N → 0 < N →
    ArithmeticFunction.sigma 1 N = 2 * N → ¬ (2 ^ 2 ^ n + 1) ∣ N := by
  sorry

end OMA.S_mse_2960850
