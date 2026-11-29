import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Zariski tangent space of a scheme as the vector space of derivations

Source: https://mathoverflow.net/questions/87150

For a point `x` of a scheme with local ring `R = 𝒪_{X,x}`, maximal ideal `𝔪` and residue
field `κ = R/𝔪`, every derivation `D : R → κ` vanishes on `𝔪²` and so restricts to a
`κ`-linear map `𝔪/𝔪² → κ`. This gives the natural inclusion
`Der(R, κ) ↪ (𝔪/𝔪²)^*`. For schemes of finite type over an algebraically closed field it is
an isomorphism. The question asks for other situations in which this inclusion is proper.

The example from the comments (David Speyer) is `X = Spec ℤ_p` at its closed point: there
every derivation `ℤ_p → 𝔽_p` is zero, while `𝔪/𝔪² = (p)/(p²)` is a nonzero `𝔽_p`-vector
space, so its dual is nonzero and the inclusion is proper. Derivations of a scheme with no
base are absolute, that is `ℤ`-linear.

Stated: there is a noetherian local ring `R` (the stalk `ℤ_p` of `Spec ℤ_p`) such that every
`ℤ`-derivation from `R` to its residue field is zero, while the cotangent space `𝔪/𝔪²` is
nonzero.
-/

namespace OMA.S_mo_87150

/-- A noetherian local ring whose derivations into the residue field all vanish although its
Zariski cotangent space `𝔪/𝔪²` is nonzero, so `Der(R, κ) ↪ (𝔪/𝔪²)^*` is proper. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R), IsNoetherianRing R ∧
      (∀ D : Derivation ℤ R (IsLocalRing.ResidueField R), D = 0) ∧
      Nontrivial (IsLocalRing.CotangentSpace R) := by
  sorry

end OMA.S_mo_87150
