import Mathlib

/-!
# Invariant and coinvariant lattices of involutions of `E_8`

Source: https://mathoverflow.net/questions/104523

Question (MathOverflow 104523). Let `L` be the lattice attached to the Dynkin diagram of type
`E_8`. The asker wants to understand the involutions of `L`, together with their invariant
lattice `L^+` and coinvariant lattice `L^-`, and expects the two to be isomorphic.

`main` states that claim: for every involutive isometry `σ` of the `E_8` lattice, the invariant
lattice `L^+ = {x | σ x = x}` and the coinvariant lattice `L^- = {x | σ x = -x}` are isometric.

Conventions:
* The `E_8` lattice is `ℤ^8` with the bilinear form `B x y = dotProduct x (C y)`, where `C`
  is the Cartan matrix `CartanMatrix.E₈`.
* An isometry of lattices is an additive isomorphism preserving `B`.
-/

namespace OMA.S_mo_104523

/-- The bilinear form of the `E_8` lattice. -/
def B (x y : Fin 8 → ℤ) : ℤ := dotProduct x (Matrix.mulVec CartanMatrix.E₈ y)

/-- The invariant lattice `L^+` of `σ`. -/
def Lplus (σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)) : AddSubgroup (Fin 8 → ℤ) :=
  (σ.toAddMonoidHom - AddMonoidHom.id _).ker

/-- The coinvariant lattice `L^-` of `σ`. -/
def Lminus (σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)) : AddSubgroup (Fin 8 → ℤ) :=
  (σ.toAddMonoidHom + AddMonoidHom.id _).ker

/-- For every involutive isometry `σ` of the `E_8` lattice, `L^+` and `L^-` are isometric. -/
theorem main :
    ∀ σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ), (∀ x, σ (σ x) = x) → (∀ x y, B (σ x) (σ y) = B x y) →
      ∃ e : Lplus σ ≃+ Lminus σ, ∀ a b : Lplus σ, B (e a) (e b) = B a b := by
  sorry

end OMA.S_mo_104523
