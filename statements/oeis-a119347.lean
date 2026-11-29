import Mathlib

/-!
# OEIS A119347: number of distinct sums of distinct divisors of n

Source: https://oeis.org/A119347
Credit: Sudharsan Rajendiran

A119347(n) is the number of distinct sums of nonempty sets of distinct divisors of `n` (offset 1;
0, the empty sum, is not counted). Amiram Eldar noted (Jun 13 2020) that the indices of records
of this sequence are exactly the highly abundant numbers (A002093) except 3 and 10, provided
Jaycob Coleman's conjecture at A002093 holds: every highly abundant number greater than 10 is a
practical number (A005153). We state this conditional claim.

Conventions: `sigma(k) = Sum_{d ∣ k} d`. A highly abundant number is `k >= 1` with
`sigma(m) < sigma(k)` for all `1 <= m < k`. A practical number is `m >= 1` such that every
`j <= sigma(m)` is a sum of distinct divisors of `m`. A record index is `n >= 1` with
`a(m) < a(n)` for all `1 <= m < n`.
-/

namespace OMA.S_oeis_a119347

/-- A119347(n): the number of distinct sums of nonempty sets of distinct divisors of `n`. -/
def a (n : ℕ) : ℕ :=
  ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d)).card

/-- The sum of divisors `sigma(k)`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- Highly abundant numbers (A002093). -/
def HighlyAbundant (k : ℕ) : Prop := 1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → m < k → sigma m < sigma k

/-- Practical numbers (A005153). -/
def Practical (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j : ℕ, j ≤ sigma m → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = j

/-- `n` is the index of a record of A119347. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → a m < a n

theorem main :
    (∀ k : ℕ, HighlyAbundant k → 10 < k → Practical k) →
      ∀ n : ℕ, IsRecord n ↔ (HighlyAbundant n ∧ n ≠ 3 ∧ n ≠ 10) := by
  sorry

end OMA.S_oeis_a119347
