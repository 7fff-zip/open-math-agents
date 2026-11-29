import Mathlib

namespace OMA.S_mo_299756

def diagMap {R : Type*} [Zero R] [One R] (m : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![m, 0; 0, 1]

theorem main : ∀ {R : Type*} [CommRing R] (m : R),
    (∃ x : R, x * x = m) ↔
      ∃ X : Matrix (Fin 2) (Fin 2) R, X * X = diagMap m := by
  sorry

end OMA.S_mo_299756
