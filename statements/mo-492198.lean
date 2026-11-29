import Mathlib

/-!
# Unit index of CM-fields when the maximal real subfield has a unit of norm -1

Source: https://mathoverflow.net/questions/492198
Credit: @max-otc

Claim: for a CM-field L with maximal totally real subfield K = L^+, if some unit of K has absolute norm -1 to Q,
then the unit index [U_L : μ(L) U_K] equals 1.
Conventions: a CM-field is modelled as a number field extension L/K with K totally real, L totally complex,
and [L:K] = 2. Then K is L^+. U_L = (𝓞 L)ˣ, μ(L) = its torsion subgroup, U_K is the image of (𝓞 K)ˣ.
The norm is Algebra.norm ℚ on K.
-/

namespace OMA.S_mo_492198

open NumberField

/-- The subgroup μ(L) · U_K of the unit group of 𝓞 L. -/
def muTimesUnits (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] :
    Subgroup (𝓞 L)ˣ :=
  CommGroup.torsion (𝓞 L)ˣ ⊔ (Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom).range

theorem main : ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L],
    IsTotallyReal K → IsTotallyComplex L → Module.finrank K L = 2 →
    (∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) →
    (muTimesUnits K L).index = 1 := by
  sorry

end OMA.S_mo_492198
