import Mathlib

/-!
# Ascent for projective modules

Source: https://mathoverflow.net/questions/392112
Credit: @koolkao

## The problem (as the source states it)

Let $A \subseteq B \subseteq C$ be commutative rings such that: (1) $B$ is a projective
$A$-module, (2) $C$ is a finitely presented $B$-module and (3) $C$ is a flat $A$-module.
Does it follow that $C$ is a projective $A$-module?

## Formalization notes

* The chain of subrings $A \subseteq B \subseteq C$ is modelled by commutative rings with
  algebra maps `A → B → C` (and `A → C`, compatible via `IsScalarTower A B C`) such that
  `algebraMap A B` and `algebraMap B C` are injective. The module structures in (1)-(3) are the
  ones induced by these algebra maps.
* Condition (2) is `Module.FinitePresentation B C`: finitely presented as a `B`-module, exactly
  as the source writes it (not as a `B`-algebra).
* The rings are taken in `Type` (universe 0); this is harmless for a counterexample.
* The answer is no, so `main` states the negation of the universal claim. The counterexample,
  from the comments (by Z. M, accepted by the asker), is `A = ℤ`, `B = ℤ[T]`,
  `C = B × ℤ[1/p]` with `T ↦ (T, 1/p)`; we use `p = 2`.
-/

namespace OMA.S_mo_392112

theorem main : ¬ ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C],
    Function.Injective (algebraMap A B) → Function.Injective (algebraMap B C) →
    Module.Projective A B → Module.FinitePresentation B C → Module.Flat A C →
    Module.Projective A C := by
  sorry

end OMA.S_mo_392112
