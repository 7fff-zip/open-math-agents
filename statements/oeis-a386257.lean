import Mathlib

/-!
# OEIS A386257: numbers k such that k + A067666(k) is a square

Source: https://oeis.org/A386257
Credit: Sudharsan Rajendiran

A386257 lists the numbers `k` such that `k + A067666(k)` is a square, where A067666(k) is the sum of
the squares of the prime factors of `k` counted with multiplicity. The entry remarks that the
generalized Bunyakovsky conjecture implies that there are infinitely many pairs of primes `(p, q)` with
`4q = 21p^2 - 10p - 99`, and that for such `p` and `q`, `5pq` is a term. We state both claims as a
conjunction: the first as an implication from the hypothesis, the second unconditionally.

Conventions: the generalized Bunyakovsky conjecture (Schinzel's Hypothesis H) is: for every finite
family of irreducible polynomials `f_i ∈ ℤ[X]` with positive leading coefficients such that no prime
divides `∏ f_i(m)` for every integer `m`, there are infinitely many natural numbers `m` at which all
`f_i(m)` are (positive) primes. The relation `4q = 21p^2 - 10p - 99` is taken in `ℤ`.
-/

namespace OMA.S_oeis_a386257

/-- The generalized Bunyakovsky conjecture (Schinzel's Hypothesis H). -/
def GenBunyakovsky : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- A067666(k): the sum of the squares of the prime factors of `k`, counted with multiplicity. -/
def sumSqPrimeFactors (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * p ^ 2

/-- The terms of A386257: `k >= 1` such that `k + A067666(k)` is a square. -/
def S : Set ℕ := {k | 1 ≤ k ∧ IsSquare (k + sumSqPrimeFactors k)}

theorem main :
    (GenBunyakovsky →
      Set.Infinite {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
        4 * (pq.2 : ℤ) = 21 * (pq.1 : ℤ) ^ 2 - 10 * pq.1 - 99}) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → 4 * (q : ℤ) = 21 * (p : ℤ) ^ 2 - 10 * p - 99 → 5 * p * q ∈ S := by
  sorry

end OMA.S_oeis_a386257
