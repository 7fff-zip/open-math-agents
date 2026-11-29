import Mathlib

/-!
# OEIS A375009: Smallest middle prime Q of consecutive primes P, Q, R with ⌊(R-Q)(Q-P)/8⌋ = n

Source: https://oeis.org/A375009
Credit: Sudharsan Rajendiran

A375009(n) is the smallest prime `Q` of a consecutive prime triple `P, Q, R` such that
`⌊(R - Q)(Q - P)/8⌋ = n`. Robert Israel remarked (Sep 2024) that Dickson's conjecture implies:
if `n ≡ 0` or `1 (mod 3)` there are infinitely many primes `Q` such that `Q - 2` is the previous
prime and `Q + 4n` is the next prime, and if `n ≡ 2 (mod 3)` there are infinitely many primes `Q`
such that `Q - 2` is the previous prime and `Q + 4n + 2` is the next prime.

Conventions: `n` ranges over the indices `n ≥ 1` of the sequence. `Q - 2` is the previous prime
and `Q + g` is the next prime means that `Q - 2`, `Q`, `Q + g` are prime and no number strictly
between `Q - 2` and `Q`, or strictly between `Q` and `Q + g`, is prime. Dickson's conjecture is
stated for finitely many linear forms `a_i m + b_i` with `a_i ≥ 1` and no fixed prime divisor of
their product.
-/

namespace OMA.S_oeis_a375009

/-- Dickson's conjecture. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ), (∀ i, 1 ≤ a i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (a i * m + b i)) →
    Set.Infinite {m : ℕ | ∀ i, 0 < a i * m + b i ∧ (a i * m + b i).natAbs.Prime}

/-- `Q` is a prime whose previous prime is `Q - 2` and whose next prime is `Q + g`. -/
def GapPair (g Q : ℕ) : Prop :=
  2 ≤ Q ∧ (Q - 2).Prime ∧ Q.Prime ∧ (Q + g).Prime ∧
    (∀ m ∈ Finset.Ioo (Q - 2) Q, ¬ m.Prime) ∧ (∀ m ∈ Finset.Ioo Q (Q + g), ¬ m.Prime)

theorem main :
    DicksonConjecture →
      (∀ n : ℕ, 1 ≤ n → (n % 3 = 0 ∨ n % 3 = 1) → Set.Infinite {Q : ℕ | GapPair (4 * n) Q}) ∧
      (∀ n : ℕ, 1 ≤ n → n % 3 = 2 → Set.Infinite {Q : ℕ | GapPair (4 * n + 2) Q}) := by
  sorry

end OMA.S_oeis_a375009
