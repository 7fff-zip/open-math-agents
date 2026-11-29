import Mathlib

/-!
# A power-sum characterization of irregular primes

Source: https://mathoverflow.net/questions/92710
Credit: @jarrettbranch

The question asks for characterizations of irregular primes other than class numbers or Bernoulli
numbers, and gives *a conjectured example: A prime `p` is irregular if and only if there exists some
even integer `2 ≤ n ≤ p - 3` such that `p^2 ∣ 1^n + 2^n + ⋯ + (p-1)^n + p^n`*.

Conventions:
* By Kummer's criterion, an odd prime `p` is irregular iff `p` divides the numerator of some
  Bernoulli number `B_k` with `k` even, `2 ≤ k ≤ p - 3`; this is the definition used (`bernoulli k`
  is Mathlib's rational Bernoulli number).
* `main` states the conjectured equivalence for all odd primes `p`.
-/

namespace OMA.S_mo_92710

/-- `p` is irregular (Kummer's criterion). -/
def Irregular (p : ℕ) : Prop :=
  ∃ k, Even k ∧ 2 ≤ k ∧ k ≤ p - 3 ∧ (p : ℤ) ∣ (bernoulli k).num

/-- The conjectured characterization of mo-92710. -/
theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p →
    (Irregular p ↔ ∃ n, Even n ∧ 2 ≤ n ∧ n ≤ p - 3 ∧ p ^ 2 ∣ ∑ j ∈ Finset.Icc 1 p, j ^ n) := by
  sorry

end OMA.S_mo_92710
