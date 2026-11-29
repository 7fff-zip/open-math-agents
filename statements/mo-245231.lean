import Mathlib

namespace OMA.S_mo_245231

def Dissipative {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  ∀ x : A.domain, inner ℝ (A x) (x : H) ≤ 0

def Intertwines {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (D : H →L[ℝ] K) (A : H →ₗ.[ℝ] H) (B : K →ₗ.[ℝ] K) : Prop :=
  ∀ x : A.domain, ∃ y : B.domain, (y : K) = D (x : H) ∧ B y = D (A x)

/-- When D is the gradient, the operator G in the question is D adjoint
composed with D. Two sufficient conditions are domain-preserving
commutation with a square root of G, or intertwining by D with a
dissipative operator on the gradient space.
Source: https://mathoverflow.net/questions/245231 -/
theorem main :
    ∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      (D : H →L[ℝ] K) (A : H →ₗ.[ℝ] H),
      Dissipative A →
      ((∃ S : H →L[ℝ] H, S.adjoint.comp S = D.adjoint.comp D ∧ Intertwines S A A) ∨
        ∃ B : K →ₗ.[ℝ] K, Dissipative B ∧ Intertwines D A B) →
      ∀ x : A.domain, inner ℝ ((D.adjoint.comp D) (A x)) (x : H) ≤ 0 := by
  sorry

end OMA.S_mo_245231
