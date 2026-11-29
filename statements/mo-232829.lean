import Mathlib

/-!
# Maximal length of filter regular sequence

Source: https://mathoverflow.net/questions/232829
Credit: @Aryan-Poonacha

I use the usual standard grading over A: the degree-zero ring is A and R is
generated over A by finitely many degree-one elements. As in the displayed
definition in the question, the elements of the sequence are required to lie
in I. The list records the most recently chosen element first.
-/

namespace OMA.S_mo_232829

def FilterRegular {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) : List R → Prop
  | [] => True
  | x :: xs => FilterRegular (M := M) I xs ∧ x ∈ I ∧
      ∀ P ∈ associatedPrimes R
        (M ⧸ (Ideal.span {r : R | r ∈ xs}) • (⊤ : Submodule R M)),
        ¬ I ≤ P → x ∉ P

theorem main : ∀ (A R : Type*) [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] [Algebra.FiniteType A R] (G : ℕ → Submodule A R)
    [GradedAlgebra G], Function.Injective (algebraMap A R) →
    (G 0 : Set R) = Set.range (algebraMap A R) → Algebra.adjoin A (G 1 : Set R) = ⊤ →
    ∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (H : ℤ → AddSubgroup M) [DirectSum.Decomposition H],
      (∀ (d : ℕ) (i : ℤ) (r : R) (m : M), r ∈ G d → m ∈ H i → r • m ∈ H (d + i)) →
      ∀ (I : HomogeneousIdeal G) (n : ℕ), ∃ xs : List R,
        xs.length = n ∧ FilterRegular (M := M) I.toIdeal xs := by
  sorry

end OMA.S_mo_232829
