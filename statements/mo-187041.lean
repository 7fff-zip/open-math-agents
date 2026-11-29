import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Sets which are unions of translates of each other but aren't single translates

Source: https://mathoverflow.net/questions/187041 (Bartek, 2014-11-13)
Credit: @yhay81

The question asks for which abelian groups `M` there are `A, B ⊆ M` such that `A` is a
union of translates of `B`, `B` is a union of translates of `A`, and `A` is not a single
translate of `B`. This file states the case `M = ℤ × ℤ`, settled positively in a comment
by the pair `A = {y > √2 x}`, `B = {y > √2 x + 1/2}` (unions of any size are allowed).
-/

namespace OMA.S_mo_187041

theorem main : ∃ A B : Set (ℤ × ℤ),
    (∃ X : Set (ℤ × ℤ), A = ⋃ t ∈ X, (fun b => t + b) '' B) ∧
    (∃ Y : Set (ℤ × ℤ), B = ⋃ t ∈ Y, (fun a => t + a) '' A) ∧
    ∀ t : ℤ × ℤ, A ≠ (fun b => t + b) '' B := by
  sorry

end OMA.S_mo_187041
