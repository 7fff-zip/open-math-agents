import Mathlib

/-!
# A095371: distinct prime factors of record-setting repunits

Source: https://oeis.org/A095371
Credit: @max-otc

Claim (Chai Wah Wu's conjecture): a(24) = 73, a(25) = 94, a(26) = 99, and a(27) ≥ 107, a(28) ≥ 127, a(29) ≥ 136, a(30) ≥ 140, a(31) ≥ 151, a(32) ≥ 159, a(33) ≥ 163, a(34) ≥ 178, a(35) ≥ 184, a(36) ≥ 213, a(37) ≥ 214.
Conventions: offset 1. The record indices k ≥ 1 (A328899) are those with ω(R_k) strictly greater than ω(R_j) for all 1 ≤ j < k, so k = 1 is the first record. a(n) is ω of the repunit at the n-th such k.
-/

namespace OMA.S_oeis_a095371

/-- The k-th repunit (10^k - 1)/9. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- k ≥ 1 is a record index: the repunit has strictly more distinct prime factors than all earlier ones. -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → (repunit j).primeFactors.card < (repunit k).primeFactors.card

/-- A095371 with offset 1: number of distinct prime factors of the n-th record-setting repunit. -/
noncomputable def a (n : ℕ) : ℕ := (repunit (Nat.nth IsRecord (n - 1))).primeFactors.card

/-- The conjectured values and lower bounds. -/
theorem main : a 24 = 73 ∧ a 25 = 94 ∧ a 26 = 99 ∧ 107 ≤ a 27 ∧ 127 ≤ a 28 ∧
    136 ≤ a 29 ∧ 140 ≤ a 30 ∧ 151 ≤ a 31 ∧ 159 ≤ a 32 ∧ 163 ≤ a 33 ∧
    178 ≤ a 34 ∧ 184 ≤ a 35 ∧ 213 ≤ a 36 ∧ 214 ≤ a 37 := by
  sorry

end OMA.S_oeis_a095371
