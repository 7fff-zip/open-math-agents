import Mathlib

/-!
# OEIS A128277: Products m of 4 odd primes with d + 2m/d prime for all d | 2m

Source: https://oeis.org/A128277
Credit: Sudharsan Rajendiran

A128277 lists, in increasing order, the integers `m` that are products of 4 odd primes such that
`d + 2m/d` is prime for every divisor `d` of `2m`. The entry states: (1) `a(6) > 2*10^9`, i.e.
there are at most 5 terms up to `2*10^9`; (2) (C. Pomerance) the prime k-tuple conjecture implies the
sequence is infinite. (Donovan Johnson later extended the search, giving 16 terms below `4*10^11`.)
We state the conjunction: the terms `≤ 2*10^9` are exactly the first five listed
(93081, 449985, 1523705, 301921991, 899343761), and the prime k-tuple conjecture implies infinitely
many terms.

Conventions: a product of 4 odd primes is an odd `m` with 4 prime factors counted with multiplicity
(the divisor condition forces `m` squarefree). The prime k-tuple conjecture is taken in Dickson's
form: for any finitely many linear forms `a_i x + b_i` with `a_i > 0` such that no prime divides the
product of their values for every `x`, there are infinitely many `x` at which all are prime.
-/

namespace OMA.S_oeis_a128277

/-- The prime k-tuple conjecture (Dickson's form). -/
def PrimeKTuple : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- `m` is a term: an odd product of 4 primes with `d + 2m/d` prime for every `d ∣ 2m`. -/
def IsTerm (m : ℕ) : Prop :=
  Odd m ∧ m.primeFactorsList.length = 4 ∧ ∀ d : ℕ, d ∣ 2 * m → (d + 2 * m / d).Prime

theorem main :
    {m : ℕ | IsTerm m ∧ m ≤ 2 * 10 ^ 9} = {93081, 449985, 1523705, 301921991, 899343761} ∧
    (PrimeKTuple → Set.Infinite {m : ℕ | IsTerm m}) := by
  sorry

end OMA.S_oeis_a128277
