import Mathlib

/-!
# A non-Noetherian r-Noetherian Dedekind ring with Noetherian total quotient ring

Source: https://mathoverflow.net/questions/228187
Credit: @koolkao

## The problem (as the source states it)

A commutative ring is said to be r-Noetherian if every regular ideal is finitely generated, where
an ideal is said to be regular if it contains a non-zerodivisor. Does there exist a non-Noetherian
r-Noetherian commutative ring whose total quotient ring is Noetherian?

EDIT: A commutative ring is Dedekind if every regular ideal is invertible. (A domain is Dedekind if
and only if it is a Dedekind domain.) Does there exist a non-Noetherian Dedekind ring whose total
quotient ring is Noetherian?

## Formalization notes

* A commutative ring is `CommRing R` with `R : Type` (an example in the lowest universe answers
  the existence question).
* A non-zerodivisor is an element of Mathlib's `nonZeroDivisors R` (`x * y = 0 → y = 0` and
  `y * x = 0 → y = 0`; in a commutative ring these coincide). An ideal is regular when it contains
  such an element (`IsRegularIdeal`).
* r-Noetherian (`IsRNoetherian`): every regular ideal `I` satisfies `I.FG`.
* Noetherian is Mathlib's `IsNoetherianRing`.
* The total quotient ring is the localization at all non-zerodivisors, Mathlib's `FractionRing R`
  (`Localization (nonZeroDivisors R)`), which for a non-domain is exactly the total quotient ring.
* Dedekind in the regular-ideal sense (`IsDedekindRing'`, primed so as not to clash with Mathlib's
  `IsDedekindRing`/`IsDedekindDomain`, which mean Noetherian, dimension at most one and integrally
  closed): every regular ideal `I` is invertible as a fractional ideal, i.e. there is an
  `R`-submodule `J` of the total quotient ring `FractionRing R` with `I * J = 1`, where `I` is
  pushed into `FractionRing R` by `Submodule.map (Algebra.linearMap R (FractionRing R))` and `1` is
  the submodule spanned by `1` (the image of `R`). This is the standard notion of an invertible
  ideal in a ring with zerodivisors; `J` is then automatically the colon `(R : I)`.
* Both questions have answer yes, and one ring answers both (the asker's own example), so `main`
  states a single ring that is non-Noetherian, r-Noetherian and Dedekind, with Noetherian total
  quotient ring. This implies each existence claim separately.
-/

namespace OMA.S_mo_228187

/-- An ideal is regular if it contains a non-zerodivisor. -/
def IsRegularIdeal {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∃ x ∈ I, x ∈ nonZeroDivisors R

/-- A commutative ring is r-Noetherian if every regular ideal is finitely generated. -/
def IsRNoetherian (R : Type) [CommRing R] : Prop :=
  ∀ I : Ideal R, IsRegularIdeal I → I.FG

/-- A commutative ring is Dedekind (in the regular-ideal sense) if every regular ideal `I` is
invertible: some `R`-submodule `J` of the total quotient ring satisfies `I * J = 1`. -/
def IsDedekindRing' (R : Type) [CommRing R] : Prop :=
  ∀ I : Ideal R, IsRegularIdeal I →
    ∃ J : Submodule R (FractionRing R),
      Submodule.map (Algebra.linearMap R (FractionRing R)) I * J = 1

/-- There is a non-Noetherian commutative ring that is both r-Noetherian and Dedekind (in the
regular-ideal sense) and whose total quotient ring is Noetherian. -/
theorem main : ∃ (R : Type) (_ : CommRing R),
    ¬ IsNoetherianRing R ∧ IsRNoetherian R ∧ IsDedekindRing' R ∧
      IsNoetherianRing (FractionRing R) := by
  sorry

end OMA.S_mo_228187
