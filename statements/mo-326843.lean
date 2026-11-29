import Mathlib

/-!
# Calculation of Dynkin operator on free Lie rings

Source: https://mathoverflow.net/questions/326843
Credit: @Aryan-Poonacha

Use the word basis of the free associative algebra over the integers. As in the
source, brackets are left-normed and both blocks contain at least one letter.
The Dynkin operator sends the empty word to zero.
-/

namespace OMA.S_mo_326843

abbrev A := MonoidAlgebra ℤ (FreeMonoid ℕ)

noncomputable def word (letters : List ℕ) : A :=
  MonoidAlgebra.single (FreeMonoid.ofList letters) 1

noncomputable def leftNormed : List ℕ → A
  | [] => 0
  | i :: tail => tail.foldl (fun b j => ⁅b, word [j]⁆) (word [i])

noncomputable def dynkin : A →+ A :=
  MonoidAlgebra.liftNC (Int.castRingHom A).toAddMonoidHom
    (fun w : FreeMonoid ℕ => leftNormed (FreeMonoid.toList w))

theorem main : ∀ k l : ℕ, 0 < k → 0 < l →
    let p := (List.range' (k + 1) l).reverse
    let s := List.range' 1 k
    dynkin (word p * leftNormed s) = ⁅leftNormed p, leftNormed s⁆ := by
  sorry

end OMA.S_mo_326843
