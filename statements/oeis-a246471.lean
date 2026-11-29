import Mathlib

/-!
# OEIS A246471: First of the least n primes that are consecutive squarefree numbers

Source: https://oeis.org/A246471
Credit: Sudharsan Rajendiran

A246471(n), offset 1, is the first of the least `n` primes that are also consecutive terms of
A005117 (the squarefree numbers). The entry (Jens Kruse Andersen, Sep 2014) states: if the prime
k-tuple conjecture is true then `a(n)` always exists. We state this implication: under the
prime k-tuple conjecture, for every `n ≥ 1` there are `n` consecutive squarefree numbers that are
all prime.

Conventions: `n` consecutive squarefree numbers that are all prime are witnessed by an interval
`[p, q]` containing exactly `n` squarefree numbers, each of them prime. The prime k-tuple
conjecture is taken in Dickson's form: for any finitely many linear forms `a_i x + b_i` with
`a_i > 0` such that no prime divides the product of their values for every `x`, there are
infinitely many `x` at which all of them are prime.
-/

namespace OMA.S_oeis_a246471

/-- The prime k-tuple conjecture (Dickson's form). -/
def PrimeKTuple : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- There are `n` consecutive squarefree numbers, all of them prime: some interval `[p, q]`
contains exactly `n` squarefree numbers and each of them is prime. -/
def ConsecutiveSquarefreePrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, ((Finset.Icc p q).filter Squarefree).card = n ∧
    ∀ m ∈ Finset.Icc p q, Squarefree m → m.Prime

theorem main : PrimeKTuple → ∀ n : ℕ, 1 ≤ n → ConsecutiveSquarefreePrimes n := by
  sorry

end OMA.S_oeis_a246471
