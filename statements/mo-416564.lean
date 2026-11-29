import Mathlib

namespace OMA.S_mo_416564

/-- The scalar map to each maximal residue field is an isomorphism. -/
def Residually (K A : Type*) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ m : Ideal A, m.IsMaximal → Function.Bijective (algebraMap K (A ⧸ m))

/-- An ideal-generation criterion for arbitrary algebras, and a structural classification
for algebras of finite type. The empty product includes the zero algebra. -/
theorem main : ∀ (K A : Type*) [Field K] [CommRing A] [Algebra K A],
    (Residually K A ↔ ∀ (a : A) (b : K → A),
      Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) = ⊤) ∧
    (Algebra.FiniteType K A → (Residually K A ↔
      IsAlgClosed K ∨ ∃ n : ℕ, Nonempty ((A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)))) := by
  sorry

end OMA.S_mo_416564
