import Mathlib

/-!
# OEIS A174681: half-sums of two primes with prime subscripts

Source: https://oeis.org/A174681
Credit: Sudharsan Rajendiran

A174681 lists the half-sums `(p + q)/2` of two primes `p, q` with prime subscripts (terms of
A006450, `prime(prime(i))`). The entry states the PIP-Goldbach Conjecture: every sufficiently
large even number can be represented as the sum of two primes with prime subscripts. We state this.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)` (so `prime(1) = 2`); a prime with prime subscript
is `prime(i)` with `i` prime. The two summands need not be distinct (e.g. `22 = 11 + 11`).
-/

namespace OMA.S_oeis_a174681

/-- The `i`-th prime, `prime(1) = 2`. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- `p` is a prime with prime subscript (a term of A006450). -/
def IsPIP (p : ℕ) : Prop := ∃ i : ℕ, i.Prime ∧ p = prime i

theorem main :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → ∃ p q : ℕ, IsPIP p ∧ IsPIP q ∧ m = p + q := by
  sorry

end OMA.S_oeis_a174681
