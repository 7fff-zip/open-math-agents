import Mathlib

/-!
# A Banach space whose square and cube are isomorphic

Source: https://mathoverflow.net/questions/83262/square-and-cube,
the conjecture in the second question.
Finite powers use the product norm. The post leaves the base field
unspecified, so each example may be over the reals or the complexes.
The conjecture asks for a space whose square and cube are isomorphic
even though the space and its square are not.
-/

namespace OMA.S_mo_83262

def HasSquareCubeExample (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (X : Type) (norm : NormedAddCommGroup X),
    letI := norm
    ∃ (space : NormedSpace K X),
      letI := space
      CompleteSpace X ∧ ¬ Nonempty (X ≃L[K] (X × X)) ∧
        Nonempty ((X × X) ≃L[K] (X × X × X))

theorem main : HasSquareCubeExample ℝ ∨ HasSquareCubeExample ℂ := by
  sorry

end OMA.S_mo_83262
