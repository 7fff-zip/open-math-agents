import Mathlib

/-!
# OEIS A119241: number of powerful numbers between consecutive squares

Source: https://oeis.org/A119241
Credit: Sudharsan Rajendiran

A119241(n) is the number of powerful numbers (A001694) strictly between `n^2` and `(n+1)^2`
(offset 1). The entry asks whether there is an upper bound on these counts; Pettigrew conjectured
that there is no bound (the entry notes this was settled by Shiu, 1980). We state that the
sequence is unbounded.

Conventions: `m` is powerful if `m >= 1` and `p^2 ∣ m` for every prime `p ∣ m`; the count is over
`m` in the open interval `(n^2, (n+1)^2)`, matching the data (a(2) = 1 counts 8). Unboundedness is
stated for the values at `n >= 1`.
-/

namespace OMA.S_oeis_a119241

/-- `m` is powerful: positive, and every prime factor divides it at least squared. -/
def Powerful (m : ℕ) : Prop := 1 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

open Classical in
/-- A119241(n): the number of powerful numbers strictly between `n^2` and `(n+1)^2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Powerful).card

theorem main : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  sorry

end OMA.S_oeis_a119241
