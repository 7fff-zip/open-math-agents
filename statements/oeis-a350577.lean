import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A350577: Infinitely many primes with balanced binary suffixes

Source: https://oeis.org/A350577 (Gennady Eremin)
Credit: @Alienchisel

A036991 consists of numbers whose binary digits, read from the least
significant end, never have more zeros than ones. A350577 is the prime
subsequence, conjectured to be infinite.
-/

namespace OMA.S_oeis_a350577

/-- Every suffix of the binary expansion has at least as many ones as zeros.
Nat.digits gives the least significant digit first. -/
def HasBalancedBinarySuffixes (n : ℕ) : Prop :=
  let bits := Nat.digits 2 n
  ∀ k : ℕ, k ≤ bits.length → (bits.take k).count 0 ≤ (bits.take k).count 1

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ HasBalancedBinarySuffixes p} := by
  sorry

end OMA.S_oeis_a350577
