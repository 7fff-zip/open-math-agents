import Mathlib

open NumberField
open scoped NumberField

namespace OMA.S_arxiv_2408_12441

abbrev Place (F : Type) [Field F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def ramifiedPlaces (F K : Type) [Field F] [Field K] [Algebra F K] : Set (Place F) :=
  {v | match v with
    | Sum.inl p => ¬ Algebra.IsUnramifiedIn (𝓞 K) p.asIdeal
    | Sum.inr w => ¬ InfinitePlace.IsUnramifiedIn K w}

/-- Conjecture 1.1, realization of a finite automorphism group with at most one ramified place. -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F] (G : Type) [Group G] [Finite G],
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
        FiniteDimensional F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
          (ramifiedPlaces F K).Subsingleton := by
  sorry

end OMA.S_arxiv_2408_12441
