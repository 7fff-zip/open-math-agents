import Mathlib

/-!
# Primes p with (q·r) mod p prime (OEIS A338567)

Source: https://oeis.org/A338567
Credit: @jarrettbranch

A338567 lists the primes `p` such that `(q·r) mod p` is prime, where `q` and `r` are the next two
primes after `p`. Its known terms are `3, 5, 7, 13, 19, 23, 31, 89, 199`. The comments note that
`q r ≡ (q-p)(r-p) (mod p)`, so the sequence is finite once prime gaps are small enough (for instance
under Cramér's conjecture), and that maximal-gap data show *a(10) > 18361375334787046697 if it
exists.*

Conventions:
* `q = nextPrime p` and `r = nextPrime q`, where `nextPrime p` is the least prime `> p`.
* `main` states that the sequence consists exactly of the nine known terms.
-/

namespace OMA.S_oeis_a338567

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- A338567 is exactly the nine known terms. -/
theorem main : {p : ℕ | p.Prime ∧ ((nextPrime p * nextPrime (nextPrime p)) % p).Prime} =
    {3, 5, 7, 13, 19, 23, 31, 89, 199} := by
  sorry

end OMA.S_oeis_a338567
