import Mathlib

/-!
# Iterated concatenation of prime factors

Source: https://mathoverflow.net/questions/437727
Credit: @jarrettbranch

For `x > 1`, let `x_0 = x` and, if `x_n = p_1 ⋯ p_s` with `p_1 ≤ ⋯ ≤ p_s` prime, let `x_{n+1}` be
the number whose decimal digits are those of `p_1, …, p_s` concatenated in this order. The asker
observes that *this sequence tends to be stable*, i.e. it reaches a prime (after which it is
constant), e.g. `8 → 222 → 2337 → ⋯ → 11613496501723`.

Conventions:
* The prime factors with multiplicity in increasing order are `Nat.primeFactorsList`; the
  concatenation of `p_1, …, p_s` is computed by `acc ↦ acc · 10^{len(p)} + p`.
* `main` states that for every `x > 1` the sequence reaches a prime (and so becomes constant).
-/

namespace OMA.S_mo_437727

/-- Concatenate the decimal expansions of the prime factors of `x`. -/
def step (x : ℕ) : ℕ :=
  x.primeFactorsList.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- Every sequence reaches a prime. -/
theorem main : ∀ x : ℕ, 1 < x → ∃ n : ℕ, (step^[n] x).Prime := by
  sorry

end OMA.S_mo_437727
