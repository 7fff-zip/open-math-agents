import Mathlib

/-!
# Specialization and finite generation of special linear subgroups

Source: https://mathoverflow.net/questions/248287

The same subgroup gives a counterexample both for integer evaluations
in the integer special linear group and for every rational evaluation
in the rational special linear group. The latter includes reciprocals.
-/

open Matrix Polynomial

namespace OMA.S_mo_248287

theorem main :
    (∀ G : Subgroup (SpecialLinearGroup (Fin 1) (Polynomial ℤ)), G.FG) ∧
    (∀ n : ℕ, ∃ G : Subgroup (SpecialLinearGroup (Fin (n + 2)) (Polynomial ℤ)),
      ¬ G.FG ∧
      (∀ m : ℤ, (G.map (SpecialLinearGroup.map (Polynomial.evalRingHom m))).FG) ∧
      (∀ q : ℚ,
        (G.map (SpecialLinearGroup.map
          (Polynomial.eval₂RingHom (Int.castRingHom ℚ) q))).FG)) := by sorry

end OMA.S_mo_248287
