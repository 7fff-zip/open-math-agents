import Mathlib

/-!
# A086140: Prime quintuples of diameter twelve

Source: https://oeis.org/A086140
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a086140

/-- The source explicitly requires the right endpoint to be prime as well. -/
def a086140 : Set ℕ :=
  {p | p.Prime ∧ (p + 12).Prime ∧ ((Finset.Ioo p (p + 12)).filter Nat.Prime).card = 3}

def a022006 : Set ℕ :=
  {p | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime}

def a022007 : Set ℕ :=
  {p | p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime ∧ (p + 10).Prime ∧ (p + 12).Prime}

theorem main : a086140 = a022006 ∪ a022007 := by
  sorry

end OMA.S_oeis_a086140
