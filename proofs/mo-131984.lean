import OMAStatements.S_mo_131984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_131984.main := by
  intro N K hK _ A _ b _
  haveI : NeZero K := ⟨Nat.ne_of_gt hK⟩
  refine ⟨0, fun _ => 2 * (b : ℂ), ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply]
      <;> ring
    · simp [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.one_apply, hij]
  · simp
