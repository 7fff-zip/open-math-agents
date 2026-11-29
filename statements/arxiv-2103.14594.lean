import Mathlib

namespace OMA.S_arxiv_2103_14594

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The principal congruence subgroup of level two. -/
def gammaTwo : Subgroup SL :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2))).ker

abbrev derivedGammaTwo : Subgroup SL := ⁅gammaTwo, gammaTwo⁆

def trace (g : SL) : ℤ := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℤ)

def Admissible (t : ℤ) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ g ∈ derivedGammaTwo, Int.ModEq (q : ℤ) (trace g) t

def exceptionalTraces : Finset ℤ := {-1006, -1726, -2558, -4718}

/-- Conjecture 1.8, the complete exceptional set for locally admissible traces. -/
theorem main :
    ∀ t : ℤ, Admissible t →
      (¬ (∃ g ∈ derivedGammaTwo, trace g = t)) ↔ t ∈ exceptionalTraces := by
  sorry

end OMA.S_arxiv_2103_14594
