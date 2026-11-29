import Mathlib

/-!
# OEIS A267945: primes that are a prime power plus two

Source: https://oeis.org/A267945
Credit: Sudharsan Rajendiran

A267945 lists the primes of the form q + 2 with q a prime power (p^k with p prime, k ≥ 1).
Robert Israel remarked (Jan 22 2016) that the generalized Bunyakovsky conjecture implies that for
any odd k there are infinitely many terms of the form p^k + 2. We state this implication.

Conventions: the generalized Bunyakovsky conjecture is taken in the form of Schinzel's
Hypothesis H: for every finite family of irreducible polynomials f_i in ℤ[X] with positive leading
coefficients such that no prime divides the product of the f_i(m) for every integer m, there are
infinitely many natural numbers m at which all f_i(m) are (positive) primes. (It is applied to
the pair X and X^k + 2.) A term of the form p^k + 2 is a prime r with r = p^k + 2 for some
prime p.
-/

namespace OMA.S_oeis_a267945

/-- The generalized Bunyakovsky conjecture (Schinzel's Hypothesis H). -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

theorem main :
    HypothesisH →
      ∀ k : ℕ, Odd k →
        Set.Infinite {r : ℕ | r.Prime ∧ ∃ p : ℕ, p.Prime ∧ r = p ^ k + 2} := by
  sorry

end OMA.S_oeis_a267945
