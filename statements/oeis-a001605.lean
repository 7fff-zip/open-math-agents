import Mathlib

/-!
# A001605: indices of prime Fibonacci numbers

Source: https://oeis.org/A001605
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the index of the `n`-th prime Fibonacci
number, i.e. the `n`-th `k` such that `F_k` is prime.

Conjecture (folklore attached to the entry; the entry's comments
compare the observed frequency of Fibonacci primes with the Generalized
Repunit Conjecture, which predicts them forever): there are infinitely
many Fibonacci primes, i.e. `{k | F_k is prime}` is infinite.

## Encoding

* `Nat.fib` is Mathlib's Fibonacci function (`fib 1 = fib 2 = 1`,
  matching the OEIS indexing A000045).
* `main` states `{k : ℕ | Nat.Prime (Nat.fib k)}.Infinite`. The set of
  indices is infinite iff the set of prime Fibonacci numbers is
  infinite (each `F_k` has only one index here, and `F` is unbounded).
-/

namespace OMA.S_oeis_a001605

/-- The conjecture associated with A001605: infinitely many Fibonacci
numbers are prime. -/
theorem main :
    {n : ℕ | Nat.Prime (Nat.fib n)}.Infinite := by
  sorry

end OMA.S_oeis_a001605
