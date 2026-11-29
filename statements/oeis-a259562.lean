import Mathlib

/-!
# OEIS A259562: prime(n)-1 and prime(n+1)-1 with equal sums of distinct prime factors

Source: https://oeis.org/A259562
Credit: Sudharsan Rajendiran

A259562 lists the n such that the sums of the distinct prime factors of prime(n) - 1 and of
prime(n+1) - 1 are equal. Robert Israel (Jun 2015): it would follow from the generalized Bunyakovsky
conjecture that there are infinitely many primes p such that p+2, p+12, p+14, 6p^2+84p+1 and
6p^2+84p+145 are all prime and there are no primes between 6p^2+84p+1 and 6p^2+84p+145; if so,
the sequence is infinite, since it contains n with prime(n) = 6p^2+84p+1. We state: the generalized
Bunyakovsky conjecture implies that this set of p is infinite; every such p gives a term n with
prime(n) = 6p^2+84p+1; and the generalized Bunyakovsky conjecture implies the sequence is infinite.

Conventions: prime(k) = `Nat.nth Nat.Prime (k - 1)`; the sum of distinct prime factors is the sum
over `Nat.primeFactors`. The generalized Bunyakovsky conjecture is taken as Schinzel's hypothesis H:
for finitely many irreducible polynomials in ℤ[X] with positive leading coefficients whose product
has no fixed prime divisor, there are infinitely many natural numbers at which all of them are prime.
-/

namespace OMA.S_oeis_a259562

/-- Schinzel's hypothesis H (generalized Bunyakovsky conjecture). -/
def SchinzelH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ), (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval x) →
    Set.Infinite {x : ℕ | ∀ i, Prime ((f i).eval (x : ℤ))}

/-- prime(k), 1-indexed. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `n` is a term of A259562. -/
def InSeq (n : ℕ) : Prop :=
  1 ≤ n ∧ ∑ q ∈ (P n - 1).primeFactors, q = ∑ q ∈ (P (n + 1) - 1).primeFactors, q

/-- The primes p of Israel's construction. -/
def S : Set ℕ :=
  {p | p.Prime ∧ (p + 2).Prime ∧ (p + 12).Prime ∧ (p + 14).Prime ∧
    (6 * p ^ 2 + 84 * p + 1).Prime ∧ (6 * p ^ 2 + 84 * p + 145).Prime ∧
    ∀ q : ℕ, 6 * p ^ 2 + 84 * p + 1 < q → q < 6 * p ^ 2 + 84 * p + 145 → ¬ q.Prime}

theorem main :
    (SchinzelH → S.Infinite) ∧
    (∀ p ∈ S, ∀ n : ℕ, 1 ≤ n → P n = 6 * p ^ 2 + 84 * p + 1 → InSeq n) ∧
    (SchinzelH → Set.Infinite {n : ℕ | InSeq n}) := by
  sorry

end OMA.S_oeis_a259562
