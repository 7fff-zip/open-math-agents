import OMAStatements.S_mo_281060
import Mathlib

namespace OMA.P_mo_281060

open OMA.S_mo_281060

/-- The exponent sum in the generator `s`. -/
def sCount : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]

/-- The word `(s p^2)^4`. -/
def w : FreeGroup (Fin 2) := (FreeGroup.of 1 * FreeGroup.of 0 ^ 2) ^ 4

lemma w_ker : w ∈ (FreeGroup.lift gen).ker := by
  rw [MonoidHom.mem_ker]
  simp only [w, map_pow, map_mul, FreeGroup.lift_apply_of]
  apply Units.ext
  simp only [gen, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, P, S]
  decide

lemma w_not : w ∉ Subgroup.normalClosure {(FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 3} := by
  intro h
  have hle : Subgroup.normalClosure {(FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 3} ≤ sCount.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x rfl
    simp [sCount]
  have := hle h
  rw [MonoidHom.mem_ker] at this
  simp [w, sCount] at this

end OMA.P_mo_281060

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281060.main) := by
  intro h
  apply OMA.P_mo_281060.w_not
  rw [← h]
  exact OMA.P_mo_281060.w_ker
