import Mathlib

/-!
# OEIS A306440: ways of writing 2n as (p - 1)(q - 1) with primes p < q

Source: https://oeis.org/A306440
Credit: Sudharsan Rajendiran

A306440(n) (offset 0) is the number of ways of expressing `2n` as `(p - 1)(q - 1)` with `p < q`
primes. Robert Israel remarked (Mar 29 2019) that Dickson's conjecture implies that, for any
distinct odd primes `p_1, ..., p_m`, there are infinitely many `m` with every `m/(p_i - 1) + 1`
prime, so that the sequence should be unbounded. We state the implication
Dickson's conjecture → A306440 is unbounded.

Conventions: Dickson's conjecture is stated inline: for linear forms `a_i x + b_i` (`a_i > 0`)
whose product has no fixed prime divisor, there are infinitely many natural `x` making all of
them prime. Pairs `(p, q)` range over `[0, 2n+1]^2` (any solution has `p, q ≤ 2n + 1`).
Unbounded means: for every `B` there is `n` with `B ≤ a(n)`.
-/

namespace OMA.S_oeis_a306440

/-- Dickson's conjecture for finitely many linear forms `a_i x + b_i` with `a_i > 0`. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i * x + b i)) →
    Set.Infinite {x : ℕ | ∀ i, (a i * x + b i).Prime}

/-- A306440(n): the number of pairs of primes `p < q` with `(p - 1)(q - 1) = 2n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2)).filter (fun pq : ℕ × ℕ =>
    pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ (pq.1 - 1) * (pq.2 - 1) = 2 * n)).card

theorem main : DicksonConjecture → ∀ B : ℕ, ∃ n : ℕ, B ≤ a n := by
  sorry

end OMA.S_oeis_a306440
