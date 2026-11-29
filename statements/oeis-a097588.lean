import Mathlib

/-!
# Lesser Fortunate numbers are less than 8 p_n (OEIS A097588)

Source: https://oeis.org/A097588
Credit: @jarrettbranch

A097588: *a(n)=floor(P(k)/P(n)) with P(k)=lesser Fortunate numbers for P(n)# (A055211).* The comments: *Conjecture : a(n) is always < 8.*

Conventions:
* `p_n` is the `n`-th prime, `Nat.nth Nat.Prime (n-1)`, and `p_n# = primorial p_n` is the product of
  the primes `≤ p_n`. Here the lesser Fortunate number `F(n)` is the least `m > 1` with `p_n# - m` prime (A055211); the offset is `n = 2`.
* `a(n) = ⌊F(n)/p_n⌋ < 8` is equivalent to `F(n) < 8 p_n`, i.e. to the existence of some `m` with
  `1 < m < 8 p_n` having the defining property. `main` states this for all `n ≥ 2`.
-/

namespace OMA.S_oeis_a097588

/-- The conjecture of A097588. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧
    m < primorial (Nat.nth Nat.Prime (n - 1)) ∧
      (primorial (Nat.nth Nat.Prime (n - 1)) - m).Prime := by
  sorry

end OMA.S_oeis_a097588
