import Mathlib

/-!
# OEIS A128276: Least product of n odd primes m with d + 2m/d prime for all d | 2m

Source: https://oeis.org/A128276
Credit: Sudharsan Rajendiran

A128276(n), offset 1, is the least `m` that is a product of `n` odd primes such that `d + 2m/d` is
prime for every divisor `d` of `2m`. The entry states: (1) `a(5) > 2*10^9`; (2) (C. Pomerance) the
prime k-tuple conjecture implies that `a(n)` exists for all `n`. We state the conjunction:
no admissible `m ≤ 2*10^9` is a product of 5 odd primes, and the prime k-tuple conjecture implies
that for every `n ≥ 1` some admissible `m` is a product of `n` odd primes.

Conventions: a product of `n` odd primes is an odd `m` with `n` prime factors counted with
multiplicity (the divisor condition forces `m` squarefree, since `p^2 ∣ m` makes `p ∣ p + 2m/p`).
The prime k-tuple conjecture is taken in Dickson's form: for any finitely many linear forms
`a_i x + b_i` with `a_i > 0` such that no prime divides the product of their values for every `x`,
there are infinitely many `x` at which all of them are prime.
-/

namespace OMA.S_oeis_a128276

/-- The prime k-tuple conjecture (Dickson's form). -/
def PrimeKTuple : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- `d + 2m/d` is prime for every divisor `d` of `2m`. -/
def Good (m : ℕ) : Prop := ∀ d : ℕ, d ∣ 2 * m → (d + 2 * m / d).Prime

/-- `m` is a product of `n` odd primes (counted with multiplicity). -/
def OddPrimeProduct (n m : ℕ) : Prop := Odd m ∧ m.primeFactorsList.length = n

theorem main :
    (∀ m : ℕ, m ≤ 2 * 10 ^ 9 → OddPrimeProduct 5 m → ¬ Good m) ∧
    (PrimeKTuple → ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, OddPrimeProduct n m ∧ Good m) := by
  sorry

end OMA.S_oeis_a128276
