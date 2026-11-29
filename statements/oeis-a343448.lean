import Mathlib

/-!
# OEIS A343448: primes p with p + q*(r+s) prime, p, q, r, s consecutive primes

Source: https://oeis.org/A343448
Credit: Sudharsan Rajendiran

A343448 lists the primes `p` such that `p + q*(r+s)` is prime, where `p, q, r, s` are consecutive
primes. The entry states that the sequence includes `p` whenever `p, q = p+2, r = p+6, s = p+8`
are consecutive primes and `2p^2 + 19p + 28` is prime, and that the generalized Dickson conjecture
implies there are infinitely many such `p`. We state both: the inclusion, and the implication
from the generalized Dickson conjecture (taken in the form of Schinzel's Hypothesis H) to the
infinitude of such `p`.

Conventions: the `i`-th prime (0-indexed) is `Nat.nth Nat.Prime i`; consecutive primes are
`Nat.nth Nat.Prime i, ..., Nat.nth Nat.Prime (i+3)`. Hypothesis H: for every finite family of
irreducible polynomials `f_i ∈ ℤ[X]` with positive leading coefficients such that no prime divides
`∏ f_i(m)` for every integer `m`, there are infinitely many natural `m` at which all `f_i(m)` are
(positive) primes.
-/

namespace OMA.S_oeis_a343448

/-- The generalized Dickson conjecture, in the form of Schinzel's Hypothesis H. -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- `p` is a term of A343448: `p = prime(i)` and `p + q*(r+s)` is prime for the next three
primes `q, r, s`. -/
def IsTerm (p : ℕ) : Prop :=
  ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧
    (p + Nat.nth Nat.Prime (i + 1) * (Nat.nth Nat.Prime (i + 2) + Nat.nth Nat.Prime (i + 3))).Prime

/-- `p, p+2, p+6, p+8` are consecutive primes and `2p^2 + 19p + 28` is prime. -/
def Special (p : ℕ) : Prop :=
  (∃ i : ℕ, Nat.nth Nat.Prime i = p ∧ Nat.nth Nat.Prime (i + 1) = p + 2 ∧
      Nat.nth Nat.Prime (i + 2) = p + 6 ∧ Nat.nth Nat.Prime (i + 3) = p + 8) ∧
    (2 * p ^ 2 + 19 * p + 28).Prime

theorem main :
    (∀ p : ℕ, Special p → IsTerm p) ∧
      (HypothesisH → Set.Infinite {p : ℕ | Special p}) := by
  sorry

end OMA.S_oeis_a343448
