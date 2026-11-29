import Mathlib

/-!
# A261870: implications for the mixed 3x-1 process.

Source: https://oeis.org/A261870
Credit: @Aryan-Poonacha

A109732 explains the 3x-1 conjecture as entry into one of the three
cycles containing 1, 5 and 17. A minimum step count exists exactly when
some finite path exists. The greedy enumeration below starts at index zero.
-/

namespace OMA.S_oeis_a261870

def usual (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else 3*x-1

def mixed (x y : ℕ) : Prop := y = 3*x-1 ∨ x = 2*y

def conjecture : Prop := ∀ x : ℕ, 0 < x → ∃ y : ℕ,
  Relation.ReflTransGen (fun a b => b = usual a) x y ∧ (y = 1 ∨ y = 5 ∨ y = 17)

def wellDefined : Prop := ∀ x : ℕ, 0 < x → Relation.ReflTransGen mixed x 1

def entails (x y : ℕ) : Prop := y = 2*x+1 ∨ x = 3*y

def available (s : Finset ℕ) : Set ℕ := {y | y ∉ s ∧ ∃ x ∈ s, entails x y}

noncomputable def seen : ℕ → Finset ℕ
  | 0 => {1}
  | i+1 => insert (sInf (available (seen i))) (seen i)

noncomputable def a109732 : ℕ → ℕ
  | 0 => 1
  | i+1 => sInf (available (seen i))

theorem main : (conjecture → wellDefined) ∧ (wellDefined →
    Function.Injective a109732 ∧ Set.range a109732 = {x : ℕ | Odd x}) := by
  sorry

end OMA.S_oeis_a261870
