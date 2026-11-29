import Mathlib

/-!
# Parahoric subgroup over a local field

Source: https://mathoverflow.net/questions/419750
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_419750

open scoped ValuativeRel

-- Each entry of u independently ranges over the valuation ring. The lower
-- triangular entries are in πO. Enlarging the upper right entry changes its
-- ideal from O to π⁻¹O.
def shape {K : Type*} [Field K] [ValuativeRel K] (π : 𝒪[K]) (enlarged : Bool)
    (u : Matrix (Fin 3) (Fin 3) 𝒪[K]) : Matrix (Fin 3) (Fin 3) K :=
  !![↑(u 0 0), ↑(u 0 1), if enlarged then (u 0 2 : K) / π else ↑(u 0 2);
     (π : K) * u 1 0, ↑(u 1 1), ↑(u 1 2);
     (π : K) * u 2 0, (π : K) * u 2 1, ↑(u 2 2)]

def cell {K : Type*} [Field K] [ValuativeRel K] (π : 𝒪[K]) (enlarged : Bool) :
    Set (Matrix (Fin 3) (Fin 3) K) :=
  {M | M.det = 1 ∧ ∃ u, M = shape π enlarged u}

def reflection {K : Type*} [Field K] (p : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, -p⁻¹; 0, 1, 0; p, 0, 0]

open scoped Pointwise

-- An irreducible in the discrete valuation ring is a uniformizer.
-- B is the determinant-one subgroup upper triangular modulo π.
theorem main : ∀ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (π : 𝒪[K]), Irreducible π →
    let B := cell π false
    B ∪ B * {reflection (π : K)} * B = cell π true := by
  sorry

end OMA.S_mo_419750
