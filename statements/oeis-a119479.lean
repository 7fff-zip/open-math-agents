import Mathlib

/-!
# OEIS A119479: longest run of consecutive integers having exactly n divisors

Source: https://oeis.org/A119479
Credit: Sudharsan Rajendiran

A119479(n) is the length of the longest run of consecutive positive integers each having exactly
`n` divisors (offset 1). Vladimir Letsko observed (Jul 18 2016) that Schinzel's Hypothesis H would
imply:
- `a(2p) = 3` for all primes `p > 3`;
- `a(2pq) = 3` for all primes `p, q` with `gcd(p-1, q-1) > 4`;
- `a(6p) = 5` for all odd primes `p`;
- `a(n) = 7` for all `n > 4` divisible by 4 and not divisible by 3.
We state this implication exactly as a conditional: Hypothesis H implies the conjunction.

Conventions: `a(n) = L` is expressed as `IsGreatest (runs n) L`, where `runs n` is the set of
lengths `L` such that some `m >= 1` has `m, m+1, ..., m+L-1` all with exactly `n` divisors.
In the second item we read `2pq` with `p ≠ q` (distinct primes, the usual meaning of writing
`pq`). Hypothesis H: for every finite family of irreducible polynomials `f_i ∈ ℤ[X]` with positive
leading coefficients such that no prime divides `∏ f_i(m)` for every integer `m`, there are
infinitely many natural numbers `m` at which all `f_i(m)` are (positive) primes.
-/

namespace OMA.S_oeis_a119479

/-- Schinzel's Hypothesis H. -/
def HypothesisH : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- The lengths of runs of consecutive positive integers each having exactly `n` divisors. -/
def runs (n : ℕ) : Set ℕ :=
  {L | ∃ m : ℕ, 1 ≤ m ∧ ∀ i < L, (m + i).divisors.card = n}

theorem main :
    HypothesisH →
      (∀ p : ℕ, p.Prime → 3 < p → IsGreatest (runs (2 * p)) 3) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 4 < Nat.gcd (p - 1) (q - 1) →
        IsGreatest (runs (2 * p * q)) 3) ∧
      (∀ p : ℕ, p.Prime → Odd p → IsGreatest (runs (6 * p)) 5) ∧
      (∀ n : ℕ, 4 < n → 4 ∣ n → ¬ 3 ∣ n → IsGreatest (runs n) 7) := by
  sorry

end OMA.S_oeis_a119479
