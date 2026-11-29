import Mathlib

/-!
# OEIS A376929: Products of 5 distinct primes sandwiched between sphenic numbers

Source: https://oeis.org/A376929
Credit: Sudharsan Rajendiran

A376929 lists the numbers `n` that are products of 5 distinct primes such that `n - 1` and `n + 1`
are both sphenic (products of 3 distinct primes). Robert Israel remarks (Nov 2024) that Dickson's
conjecture implies that there are infinitely many terms. We state this implication.

Conventions: a product of `j` distinct primes is a squarefree number with exactly `j` prime
factors. Dickson's conjecture is stated for finitely many linear forms `c i * n + b i` with
`c i ≥ 1`: if no prime divides `∏ i, (c i * n + b i)` for every integer `n`, then there are
infinitely many natural `n` for which all the forms are positive primes.
-/

namespace OMA.S_oeis_a376929

/-- `m` is a product of `j` distinct primes. -/
def DistinctPrimeProduct (j m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactors.card = j

/-- `n` is a term of A376929: a product of 5 distinct primes with `n - 1` and `n + 1` sphenic. -/
def IsTerm (n : ℕ) : Prop :=
  DistinctPrimeProduct 5 n ∧ DistinctPrimeProduct 3 (n - 1) ∧ DistinctPrimeProduct 3 (n + 1)

/-- Dickson's conjecture on simultaneous prime values of linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

/-- Dickson's conjecture implies that A376929 has infinitely many terms. -/
theorem main : Dickson → Set.Infinite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a376929
