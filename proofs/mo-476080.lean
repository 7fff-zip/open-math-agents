import OMAStatements.S_mo_476080
import Mathlib

open Matrix

namespace MO476080

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def g : SpecialLinearGroup (Fin 2) ℤ_[2] :=
  ⟨!![2, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

noncomputable def n : SpecialLinearGroup (Fin 2) ℚ_[2] :=
  ⟨!![1, 0; -1/2, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def b : SpecialLinearGroup (Fin 2) ℚ_[2] :=
  ⟨!![2, 1; 0, 1/2], by simp [Matrix.det_fin_two]⟩

theorem left : ∃ n ∈ OMA.S_mo_476080.Nminus ℚ_[2], ∃ b ∈ OMA.S_mo_476080.Borel ℚ_[2],
    SpecialLinearGroup.map PadicInt.Coe.ringHom g = n * b := by
  refine ⟨n, ⟨by simp [n], by simp [n], by simp [n]⟩, b, by show (!![2, 1; 0, 1/2] : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 = 0; simp, ?_⟩
  apply Subtype.ext
  show (!![2, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.Coe.ringHom =
    !![1, 0; -1/2, 1] * !![2, 1; 0, 1/2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  exact map_ofNat PadicInt.Coe.ringHom 2

theorem right : ¬ ∃ n ∈ OMA.S_mo_476080.Nminus ℤ_[2], ∃ b ∈ OMA.S_mo_476080.Borel ℤ_[2],
    g = n * b := by
  rintro ⟨n, ⟨h00, h01, h11⟩, b, hb, e⟩
  have e00 := congrArg (fun m : SpecialLinearGroup (Fin 2) ℤ_[2] => m 0 0) e
  simp [g, Matrix.mul_apply, Fin.sum_univ_two, h00, h01] at e00
  have hdet := b.2
  rw [Matrix.det_fin_two] at hdet
  rw [hb, mul_zero, sub_zero, ← e00] at hdet
  have hu : IsUnit (2 : ℤ_[2]) := IsUnit.of_mul_eq_one _ hdet
  have := PadicInt.not_isUnit_iff.mpr (show ‖((2 : ℕ) : ℤ_[2])‖ < 1 by
    rw [PadicInt.norm_p]; norm_num)
  exact this (by exact_mod_cast hu)

end MO476080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476080.main) := by
  intro h
  exact MO476080.right ((h 2 MO476080.g).mp MO476080.left)
