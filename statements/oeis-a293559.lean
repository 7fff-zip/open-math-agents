import Mathlib

/-!
# OEIS A293559: least prime p such that n*(p^n-1)-1 is prime

Source: https://oeis.org/A293559
Credit: Sudharsan Rajendiran

A293559(n) (n ≥ 1) is the least prime `p` such that `n(p^n - 1) - 1` is prime. Robert Israel
noted (Oct 24 2017) that `f_n(p) = n p^n - (n+1)` is irreducible over the rationals, and thus the
generalized Bunyakovsky conjecture implies that `a(n)` always exists. We state this conditional
claim: the hypothesis implies that for every `n ≥ 1` there is a prime `p` with `n(p^n-1)-1` prime.

Formalization conventions: since the argument `p` itself must be prime, we read the generalized
Bunyakovsky conjecture as Schinzel's Hypothesis H (the version for several polynomials, here `X`
and `f_n`): for every finite family of irreducible polynomials `f_i ∈ ℤ[X]` with positive leading
coefficients such that no prime divides `prod_i f_i(m)` for every integer `m`, there are infinitely
many natural numbers `m` at which all `f_i(m)` are (positive) primes.
-/

namespace OMA.S_oeis_a293559

/-- Schinzel's Hypothesis H (generalized Bunyakovsky conjecture). -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

theorem main :
    HypothesisH → ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (n * (p ^ n - 1) - 1).Prime := by
  sorry

end OMA.S_oeis_a293559
