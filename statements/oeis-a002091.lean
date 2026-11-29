import Mathlib

/-!
# A002091: records from a strengthened Goldbach conjecture

Source: https://oeis.org/A002091
Credit: @gaudinfrederic

Definition (OEIS): "From a Goldbach conjecture: the location of
records in A185091"; `k` is in this list when `(k+1)/2` is the index
of a record in `A185091`.

Conjecture (verbatim in the entry): "A stronger version of the second
Goldbach conjecture (every odd number can be expressed as the sum of
3 primes) states that every odd number k > 5 can be written as
k = 2*p + q, p, q prime. The conjecture was posed by E. Lemoine and
later by H. Levy." `main` states that conjecture verbatim (Lemoine's
conjecture).

## Encoding

* `k` odd and `k > 5`; `p`, `q` prime; `k = 2 * p + q`.
-/

namespace OMA.S_oeis_a002091

/-- Lemoine's conjecture quoted in A002091: every odd `k > 5` is
`2 * p + q` for some primes `p`, `q`. -/
theorem main :
    ∀ k : ℕ, Odd k → 5 < k →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q := by
  sorry

end OMA.S_oeis_a002091
