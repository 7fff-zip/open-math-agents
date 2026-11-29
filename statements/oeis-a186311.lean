import Mathlib

/-!
# OEIS A186311: Least century containing exactly n primes

Source: https://oeis.org/A186311
Credit: Sudharsan Rajendiran

A186311(n) is the least `k` such that the interval `100k .. 100k + 99` has exactly `n` primes.
Charles R Greathouse IV notes (Feb 24 2011) that Dickson's conjecture implies that `a(n)` exists for
`n = 18..23`. We state this implication.

Conventions: the interval is `Finset.Icc (100k) (100k + 99)`; `a(n)` exists means some `k` has
exactly `n` primes in its interval. Dickson's conjecture: for linear forms `a_i + b_i n` with
`a_i ∈ ℤ`, `b_i ≥ 1`, such that no prime divides `∏ (a_i + b_i n)` for every `n ∈ ℕ`, there are
infinitely many `n ∈ ℕ` making all forms (positive) primes.
-/

namespace OMA.S_oeis_a186311

/-- Dickson's conjecture. -/
def Dickson : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℤ) (b : Fin m → ℕ), (∀ i, 0 < b i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ ∏ i, (a i + b i * n)) →
      Set.Infinite {n : ℕ | ∀ i, ∃ q : ℕ, q.Prime ∧ a i + b i * n = q}

/-- The number of primes in the century `100k .. 100k + 99`. -/
def primesIn (k : ℕ) : ℕ := ((Finset.Icc (100 * k) (100 * k + 99)).filter Nat.Prime).card

theorem main :
    Dickson → ∀ n : ℕ, 18 ≤ n → n ≤ 23 → ∃ k : ℕ, primesIn k = n := by
  sorry

end OMA.S_oeis_a186311
