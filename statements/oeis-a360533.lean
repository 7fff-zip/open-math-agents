import Mathlib

/-!
# A360533: a(n) = index of the diagonal of the natural number array, A000027, that includes prime(n). See Comments.

Source: https://oeis.org/A360533
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a360533

/-- The natural-number array w(r,c) of A360533, with rows and columns starting at 1. -/
def entry (r c : ℕ) : ℕ := r + (r + c - 2) * (r + c - 1) / 2

-- The source indexes a diagonal by column minus row: w(n,n+1) is on diagonal 1.
theorem main : ∀ d : ℤ, Odd d →
    {p : ℕ | p.Prime ∧ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧
      (c : ℤ) - (r : ℤ) = d ∧ entry r c = p}.Infinite := by
  sorry

end OMA.S_oeis_a360533
