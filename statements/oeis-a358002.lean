import Mathlib

/-!
# OEIS A358002: k - sopfr(k) and k + sopfr(k) are a prime and a prime square

Source: https://oeis.org/A358002
Credit: Sudharsan Rajendiran

A358002 lists the numbers `k` such that one of `k - A001414(k)` and `k + A001414(k)` is a prime and
the other is the square of a prime, where A001414(k) = sopfr(k) is the sum of the prime factors of
`k` with repetition. The entry states that the generalized Bunyakovsky conjecture implies that
there are infinitely many primes `q ≡ 11 (mod 26)` such that `p = (q^2+9)/26` and `28p + 9` are
prime, and that then `27p` is in the sequence. We state both parts: every such `q` gives the term
`27p`, and the generalized Bunyakovsky conjecture (taken in the form of Schinzel's Hypothesis H)
implies that there are infinitely many such primes `q`.

Conventions: sopfr(k) is `k.factorization.sum fun p e => p * e`; `k - sopfr(k)` is truncated
subtraction in ℕ, which is harmless since a truncated value 0 is neither a prime nor a prime
square (and a negative number is neither). Hypothesis H: for every finite family of irreducible
polynomials `f_i ∈ ℤ[X]` with positive leading coefficients such that no prime divides
`∏ f_i(m)` for every integer `m`, there are infinitely many natural `m` at which all `f_i(m)` are
(positive) primes.
-/

namespace OMA.S_oeis_a358002

/-- The generalized Bunyakovsky conjecture, in the form of Schinzel's Hypothesis H. -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- A001414(k): the sum of the prime factors of `k` counted with multiplicity. -/
def sopfr (k : ℕ) : ℕ := k.factorization.sum fun p e => p * e

/-- `x` is the square of a prime. -/
def IsPrimeSq (x : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ x = r ^ 2

/-- `k` is a term of A358002. -/
def IsTerm (k : ℕ) : Prop :=
  ((k - sopfr k).Prime ∧ IsPrimeSq (k + sopfr k)) ∨
    ((k + sopfr k).Prime ∧ IsPrimeSq (k - sopfr k))

/-- `q` is a prime with `q ≡ 11 (mod 26)` such that `(q^2+9)/26` and `28 * (q^2+9)/26 + 9` are
prime. -/
def Special (q : ℕ) : Prop :=
  q.Prime ∧ q % 26 = 11 ∧ ((q ^ 2 + 9) / 26).Prime ∧ (28 * ((q ^ 2 + 9) / 26) + 9).Prime

theorem main :
    (∀ q : ℕ, Special q → IsTerm (27 * ((q ^ 2 + 9) / 26))) ∧
      (HypothesisH → Set.Infinite {q : ℕ | Special q}) := by
  sorry

end OMA.S_oeis_a358002
