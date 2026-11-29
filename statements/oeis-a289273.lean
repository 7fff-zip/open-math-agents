import Mathlib

/-!
# A289273: complement of A242410, conjecture on counts

Source: https://oeis.org/A289273

Credit: @max-otc

Claim: A289273 is the complement of A242410 in the positive integers. The conjecture says that there is never a point where A289273 has more terms than A242410.
Conventions: 'point' is read as a bound x on the values, for every x ≥ 0. The number of terms of A289273 that are ≤ x is at most the number of terms of A242410 that are ≤ x. A242410 has offset 1, with a(1)=1 and a(n) the least number > a(n-1) that is not divisible by a(d) for any divisor d of n other than 1 and n.
Not stated here: the reading of 'point' as an index is not used, since it would be trivial.
-/

namespace OMA.S_oeis_a289273

/-- The list of the first n terms of A242410. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if n = 0 then [1] else
    seqList n ++ [sInf {m : ℕ | (seqList n).getLastD 0 < m ∧
      ∀ d ∈ Nat.divisors (n + 1), d ≠ 1 → d ≠ n + 1 →
        ¬ ((seqList n).getD (d - 1) 0 ∣ m)}]

/-- A242410 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

theorem main : ∀ x : ℕ,
    {k : ℕ | k ∈ Set.Icc 1 x ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = k}.ncard ≤
    {k : ℕ | k ∈ Set.Icc 1 x ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = k}.ncard := by
  sorry

end OMA.S_oeis_a289273
