import Mathlib

/-!
# OEIS A356295: numbers that are not the sum of a nonnegative cube and a prime

Source: https://oeis.org/A356295
Credit: Sudharsan Rajendiran

A356295 lists the positive integers `n` that cannot be written as `j^3 + p` with `j ≥ 0` and `p`
prime. The entry states the conjecture that its subsequence of noncube terms (A045911) is finite and
has 6195 terms. We state: the set of positive integers `n` that are not cubes and are not of the
form `j^3 + p` is finite and has exactly 6195 elements.
-/

namespace OMA.S_oeis_a356295

/-- Membership in A356295: `n ≥ 1` is not `j^3 + p` for any `j ≥ 0` and prime `p`. -/
def InSeq (n : ℕ) : Prop := 1 ≤ n ∧ ¬ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

/-- Conjecture: the noncube terms of A356295 form a finite set with 6195 elements. -/
theorem main :
    {n : ℕ | InSeq n ∧ ¬ ∃ m : ℕ, n = m ^ 3}.Finite ∧
      {n : ℕ | InSeq n ∧ ¬ ∃ m : ℕ, n = m ^ 3}.ncard = 6195 := by
  sorry

end OMA.S_oeis_a356295
