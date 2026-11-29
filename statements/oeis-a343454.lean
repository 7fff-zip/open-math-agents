import Mathlib

/-!
# OEIS A343454: k with k^2 + 2 sopfr(k) and k^2 - 2 sopfr(k) both prime

Source: https://oeis.org/A343454
Credit: Sudharsan Rajendiran

A343454 lists the numbers `k` such that `k^2 + 2*A001414(k)` and `k^2 - 2*A001414(k)` are primes,
where A001414(k) = sopfr(k) is the sum of the prime factors of `k` with repetition. The entry
states that the sequence includes `3p` whenever `p`, `9p^2 + 2p + 6` and `9p^2 - 2p - 6` are all
primes, and that the generalized Bunyakovsky conjecture implies there are infinitely many of these.
We state both: the inclusion, and the implication from the generalized Bunyakovsky conjecture
(taken in the form of Schinzel's Hypothesis H) to the infinitude of such numbers `3p`.

Conventions: sopfr(k) is `k.factorization.sum fun p e => p * e`; `k^2 - 2 sopfr(k)` uses
truncated subtraction in ℕ, which is harmless since a truncated value 0 is not prime (and a
negative number is not a prime). Hypothesis H: for every finite family of irreducible polynomials
`f_i ∈ ℤ[X]` with positive leading coefficients such that no prime divides `∏ f_i(m)` for every
integer `m`, there are infinitely many natural `m` at which all `f_i(m)` are (positive) primes.
-/

namespace OMA.S_oeis_a343454

/-- The generalized Bunyakovsky conjecture, in the form of Schinzel's Hypothesis H. -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- A001414(k): the sum of the prime factors of `k` counted with multiplicity. -/
def sopfr (k : ℕ) : ℕ := k.factorization.sum fun p e => p * e

/-- `k` is a term of A343454. -/
def IsTerm (k : ℕ) : Prop :=
  (k ^ 2 + 2 * sopfr k).Prime ∧ (k ^ 2 - 2 * sopfr k).Prime

/-- `p`, `9p^2 + 2p + 6` and `9p^2 - 2p - 6` are all primes. -/
def Special (p : ℕ) : Prop :=
  p.Prime ∧ (9 * p ^ 2 + 2 * p + 6).Prime ∧ (9 * p ^ 2 - 2 * p - 6).Prime

theorem main :
    (∀ p : ℕ, Special p → IsTerm (3 * p)) ∧
      (HypothesisH → Set.Infinite {k : ℕ | ∃ p : ℕ, Special p ∧ k = 3 * p}) := by
  sorry

end OMA.S_oeis_a343454
