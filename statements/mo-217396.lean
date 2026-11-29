import Mathlib

/-!
# Convexity on the cube and submodularity on its vertices

Source: https://mathoverflow.net/questions/217396

The question asks when a function that is convex on the cube `[-1, 1]^n` restricts to a
submodular function on the vertex set `{-1, 1}^n` (identified with the subsets of
`{1, …, n}`, so that union and intersection become coordinatewise maximum and minimum).
We state the basic version: does convexity on `[-1, 1]^n` always imply that the restriction
to `{-1, 1}^n` is submodular, i.e. `f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y` for all vertices
`x, y`?
-/

namespace OMA.S_mo_217396

theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ConvexOn ℝ (Set.Icc (-1) 1) f →
      ∀ x y : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) → (∀ i, y i = 1 ∨ y i = -1) →
        f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y := by
  sorry

end OMA.S_mo_217396
