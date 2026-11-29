import Mathlib

namespace OMA.S_mo_242870

/-- Surjectivity of entrywise reduction on determinant-one matrices. -/
def ReductionSurjective (R : Type*) [CommRing R] (I : Ideal R) (n : ℕ) : Prop :=
  Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I))

/-- A semilocal quotient suffices. Reduction is surjective for every ideal of a
Dedekind domain and also for every ideal of an order in one. The last clause
allows any subring over which the Dedekind domain is integral, including orders. -/
theorem main :
    (∀ (R : Type*) [CommRing R] (I : Ideal R) (n : ℕ),
      Finite (MaximalSpectrum (R ⧸ I)) → ReductionSurjective R I n) ∧
    (∀ (R : Type*) [CommRing R] [IsDedekindDomain R]
      (I : Ideal R) (n : ℕ), ReductionSurjective R I n) ∧
    (∀ (O : Type*) [CommRing O] [IsDedekindDomain O]
      (R : Subring O) [Algebra.IsIntegral R O] (I : Ideal R) (n : ℕ),
      ReductionSurjective R I n) := by
  sorry

end OMA.S_mo_242870
