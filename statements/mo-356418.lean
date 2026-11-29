import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Cantor–Bernstein in a closed symmetric monoidal category

Source: https://mathoverflow.net/questions/356418 (Cat_W, 3 April 2020).
Credit: @yhay81

The question asks: in a closed symmetric monoidal category with `[I, X] ≅ X` for all objects
`X` (here `[I, X]` is the internal hom `(ihom (𝟙_ C)).obj X` out of the monoidal unit), do
monomorphisms `A → B` and `B → A` imply `A ≅ B`?

The claim is stated for categories whose objects form a `Type 1` and whose hom-sets lie in
`Type` (this covers the usual large categories of modules, such as abelian groups); a
counterexample in this range already answers the question.
-/

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_356418

/-- In every closed symmetric monoidal category with `[I, X] ≅ X` for all `X`, two objects with
monomorphisms in both directions are isomorphic. -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      [MonoidalClosed C],
      (∀ X : C, Nonempty ((ihom (𝟙_ C)).obj X ≅ X)) →
      ∀ (A B : C) (m : A ⟶ B) (n : B ⟶ A), Mono m → Mono n → Nonempty (A ≅ B) := by
  sorry

end OMA.S_mo_356418
