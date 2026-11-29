import Mathlib

/-!
# OEIS A341670: largest prime p with q^n - 1 having more divisors than p^n - 1 for all primes q > p

Source: https://oeis.org/A341670
Credit: Sudharsan Rajendiran

A341670(n) is (conjecturally) the largest prime `p` such that, for every prime `q > p`, `q^n - 1` has
more divisors than `p^n - 1`, or `-1` if no such prime exists. The entry (Jon E. Schoenfield, Feb 2021)
conjectures that `a(n)` is also the largest prime `p` for which there exists no prime `q > p` such that
`p^n - 1` and `q^n - 1` have the same number of divisors.

Formalization: for `n >= 1` let `S1 n` be the set of primes `p` with `d(q^n - 1) > d(p^n - 1)` for all
primes `q > p`, and `S2 n` the set of primes `p` such that no prime `q > p` has `d(q^n - 1) = d(p^n - 1)`,
where `d` is the number of divisors. We read the conjecture as: for every `n >= 1` and every `p`, `p` is the
largest element of `S1 n` if and only if `p` is the largest element of `S2 n` (so in particular `S1 n`
has a largest element exactly when `S2 n` does, covering the case `a(n) = -1`).
-/

namespace OMA.S_oeis_a341670

/-- Primes `p` such that every prime `q > p` has `q^n - 1` with more divisors than `p^n - 1`. -/
def S1 (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ q : ℕ, q.Prime → p < q → (p ^ n - 1).divisors.card < (q ^ n - 1).divisors.card}

/-- Primes `p` such that no prime `q > p` has `q^n - 1` with the same number of divisors as `p^n - 1`. -/
def S2 (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ q : ℕ, q.Prime → p < q → (q ^ n - 1).divisors.card ≠ (p ^ n - 1).divisors.card}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, IsGreatest (S1 n) p ↔ IsGreatest (S2 n) p := by
  sorry

end OMA.S_oeis_a341670
