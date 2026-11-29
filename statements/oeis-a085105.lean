import Mathlib

/-!
# A085105: prime(n) plus smaller primes until the sum is prime

Source: https://oeis.org/A085105
Credit: @gaudinfrederic

Definition (OEIS): starting with `prime(n)` go on adding smaller primes
until one gets a prime; `a(n)` is this prime, or `0` if no such prime
exists. The example gives `prime(6) = 13` and `13 + 11 + 7 = 31`, so
`a(6) = 31`: the primes strictly below `prime(n)` are added in
decreasing order, and `a(n) = 0` when no partial sum is prime.
`a(1) = 0` vacuously (no smaller primes exist to add) and `a(3) = 0`
since `5 + 3 + 2` is never prime (`8`, `10`).

Conjecture (verbatim in the entry): "Except a(3) no other term is
zero."

## Encoding

* `prime i` is the `i`-th prime, 1-indexed (`Nat.nth Nat.Prime (i-1)`).
* `psum n j = prime n + prime (n-1) + ... + prime (n-j)`: the sum
  after `j` additions of successively smaller primes. The process can
  use `j = 1, ..., n-1` additions, after which all smaller primes are
  exhausted.
* `a(n) = 0` iff no `psum n j` with `1 ≤ j ≤ n-1` is prime; the
  conjecture is that this happens only for `n = 3` (excluding the
  degenerate `n = 1`).
-/

namespace OMA.S_oeis_a085105

/-- The `i`-th prime, 1-indexed. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- `prime n` plus the `j` primes immediately below it, in decreasing
order. -/
noncomputable def psum (n j : ℕ) : ℕ := (Finset.range (j + 1)).sum fun i => prime (n - i)

/-- The conjecture in A085105: for every `n ≥ 2` other than `n = 3`,
some partial sum `prime n + prime (n-1) + ... + prime (n-j)` is prime,
so `a(n) ≠ 0`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → n ≠ 3 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ Nat.Prime (psum n j) := by
  sorry

end OMA.S_oeis_a085105
