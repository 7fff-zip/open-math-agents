import Mathlib

/-!
# A268494: late birds and the least missing value.

Source: https://oeis.org/A268494
Credit: @Aryan-Poonacha

A268630 starts at zero and picks the smallest unused nonnegative integer
making the square of the current term plus the new term prime. A268494
selects indices. The last assertion refers to the indices selected by the
least-missing-value rule, as in the source program.
-/

namespace OMA.S_oeis_a268494

def candidates (v : ℕ) (used : Finset ℕ) : Set ℕ :=
  {x | x ∉ used ∧ (v^2+x).Prime}

noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | i+1 =>
    let z := state i
    let v := sInf (candidates z.1 z.2)
    (v, insert v z.2)

noncomputable def a (i : ℕ) : ℕ := (state i).1

def isMex (i : ℕ) : Prop := (∀ j < i, a j ≠ a i) ∧
  ∀ x < a i, ∃ j < i, a j = x

theorem main :
    (Function.Bijective a → ∀ i, (∀ j > i, a i < a j) ↔ isMex i) ∧
    ({i : ℕ | isMex i}.Finite ↔ ¬ Function.Bijective a) := by
  sorry

end OMA.S_oeis_a268494
