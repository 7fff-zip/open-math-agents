import Mathlib

/-!
# OEIS A397051: number of n-digit primes in the digit-sum sieve A397046

Source: https://oeis.org/A397051
Credit: Sudharsan Rajendiran

A397046 lists the numbers k whose digital sum is not divisible by any smaller term of the sequence,
with a(1) = 2 (2, 3, 5, 7, 10, 29, ...). A397050 lists the primes in A397046, and A397051(n) is the
number of n-digit terms of A397050 (4, 5, 63, 443, 2725, ...). The OEIS entry conjectures that
lim_{n -> oo} a(n+1)/a(n) = 10.

Conventions: A397046 is the set `T` of all `k ≥ 2` such that no smaller element of `T` divides the
decimal digit sum of `k`. This characterization determines `T` uniquely (by strong induction), so we
quantify over every `T` satisfying it. Counts are `Set.ncard`.
-/

namespace OMA.S_oeis_a397051

/-- `T` is the set of terms of A397046: `k ∈ T` iff `k ≥ 2` and no smaller element of `T` divides
the decimal digit sum of `k`. -/
def IsSieve (T : Set ℕ) : Prop :=
  ∀ k : ℕ, k ∈ T ↔ 2 ≤ k ∧ ∀ j ∈ T, j < k → ¬ j ∣ (Nat.digits 10 k).sum

/-- A397051(n) for the sieve set `T`: the number of `n`-digit primes in `T`. -/
noncomputable def cnt (T : Set ℕ) (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ∈ T ∧ p.Prime ∧ (Nat.digits 10 p).length = n}

theorem main :
    ∀ T : Set ℕ, IsSieve T →
      Filter.Tendsto (fun n : ℕ => (cnt T (n + 1) : ℝ) / cnt T n) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a397051
