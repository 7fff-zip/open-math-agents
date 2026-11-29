import Mathlib

/-!
# A274121: occurrence numbers of prime gaps.

Source: https://oeis.org/A274121
Credit: @Aryan-Poonacha

Index the gaps starting at zero, so the first gap is 3 minus 2. The
occurrence number includes the current gap, as in the OEIS examples.
-/

namespace OMA.S_oeis_a274121

noncomputable def gap (i : ℕ) : ℕ := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i

noncomputable def occurrence (i : ℕ) : ℕ :=
  Nat.count (fun j => gap j = gap i) (i+1)

def polignac : Prop := ∀ g : ℕ, 0 < g → Even g → {i : ℕ | gap i = g}.Infinite

theorem main : polignac → ∀ k : ℕ, 0 < k → {i : ℕ | occurrence i = k}.Infinite := by
  sorry

end OMA.S_oeis_a274121
