import Mathlib

/-!
# A356063: well-definedness of the new Lucas divisor

Source: https://oeis.org/A356063

Credit: @max-otc

Claim: let A(n) (A356062) be the smallest positive integer with exactly n Lucas divisors (distinct Lucas numbers dividing it). The conjecture says A356063 is well defined: going from A(n-1) to A(n), exactly one new Lucas divisor appears, i.e. it is not possible that two new ones arrive while one disappears.
Conventions: Lucas numbers 2, 1, 3, 4, 7, ... (A000032, index from 0); A has offset 1; the statement is for n ≥ 2, comparing A(n) with A(n-1). It is stated as: there is exactly one Lucas number dividing A(n) but not A(n-1).
-/

namespace OMA.S_oeis_a356063

/-- Lucas numbers: L 0 = 2, L 1 = 1, L (k+2) = L k + L (k+1). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (k + 2) => lucas k + lucas (k + 1)

/-- d is a Lucas number. -/
def IsLucas (d : ℕ) : Prop := ∃ k, lucas k = d

/-- Number of distinct Lucas numbers dividing m. -/
noncomputable def lucasDivCount (m : ℕ) : ℕ := {d : ℕ | d ∣ m ∧ IsLucas d}.ncard

/-- A356062: smallest positive integer with exactly n Lucas divisors. -/
noncomputable def A (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ lucasDivCount m = n}

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃! d : ℕ, IsLucas d ∧ d ∣ A n ∧ ¬ d ∣ A (n - 1) := by
  sorry

end OMA.S_oeis_a356063
