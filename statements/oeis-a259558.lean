import Mathlib

/-!
# OEIS A259558: prime(n)-1 and prime(n+1)-1 with equally many distinct prime factors

Source: https://oeis.org/A259558
Credit: Sudharsan Rajendiran

A259558 lists the n such that prime(n) - 1 and prime(n+1) - 1 have the same number of distinct
prime factors. Robert Israel (Jun 2015): Dickson's conjecture would imply that there are infinitely
many p such that p, p+6, 2p+1 and 2p+13 are prime and there are no primes between 2p+1 and 2p+13;
then n is in the sequence where 2p+1 = prime(n). We state: Dickson's conjecture implies that this set
of p is infinite; every such p gives a term n with prime(n) = 2p+1; and (consequently) Dickson's
conjecture implies that the sequence is infinite.

Conventions: prime(k) = `Nat.nth Nat.Prime (k - 1)` (prime(1) = 2); the number of distinct prime
factors is `Nat.primeFactors.card`; Dickson's conjecture is the prime k-tuple conjecture in
Dickson's form; no primes between means no prime q with 2p+1 < q < 2p+13.
-/

namespace OMA.S_oeis_a259558

/-- The prime k-tuple conjecture (Dickson's form). -/
def PrimeKTuple : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- prime(k), 1-indexed. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `n` is a term of A259558. -/
def InSeq (n : ℕ) : Prop :=
  1 ≤ n ∧ (P n - 1).primeFactors.card = (P (n + 1) - 1).primeFactors.card

/-- The primes p of Israel's construction. -/
def S : Set ℕ :=
  {p | p.Prime ∧ (p + 6).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 13).Prime ∧
    ∀ q : ℕ, 2 * p + 1 < q → q < 2 * p + 13 → ¬ q.Prime}

theorem main :
    (PrimeKTuple → S.Infinite) ∧
    (∀ p ∈ S, ∀ n : ℕ, 1 ≤ n → P n = 2 * p + 1 → InSeq n) ∧
    (PrimeKTuple → Set.Infinite {n : ℕ | InSeq n}) := by
  sorry

end OMA.S_oeis_a259558
