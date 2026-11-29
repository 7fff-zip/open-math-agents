import Mathlib

/-!
# Primes p with (p·q) mod r prime (OEIS A338566)

Source: https://oeis.org/A338566
Credit: @jarrettbranch

A338566 lists the primes `p` such that `(p·q) mod r` is prime, where `q` and `r` are the next two
primes after `p`. Its known terms are `5, 11, 19, 29, 43, 47, 283`. The comments note that
`p q ≡ (r-p)(r-q) (mod r)`, which is composite as soon as `(r-p)(r-q) < r`, *implying finiteness of
this sequence* once prime gaps are small enough (for instance under Cramér's conjecture).

Conventions:
* `q = nextPrime p` and `r = nextPrime q`, where `nextPrime p` is the least prime `> p`.
* `main` states that the sequence consists exactly of the seven known terms.
-/

namespace OMA.S_oeis_a338566

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- A338566 is exactly the seven known terms. -/
theorem main : {p : ℕ | p.Prime ∧ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime} =
    {5, 11, 19, 29, 43, 47, 283} := by
  sorry

end OMA.S_oeis_a338566
