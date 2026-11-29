import OMAStatements.S_mo_73705
import Mathlib

open OMA.S_mo_73705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73705.main) := by
  intro h
  obtain ⟨δ, hδ, hall⟩ := h 1 1 (by decide) (by decide) 1 (by decide) (by decide)
  obtain ⟨z, ⟨hz, _, _, w, _, hw, _, eqn⟩, _⟩ :=
    hall (δ / 2) (by linarith) (by linarith)
  have hz' : ‖z‖ < 1 := by simpa [rootRadius] using hz
  have him := Complex.im_le_norm z
  have heq := congrArg Complex.im eqn
  norm_num [Complex.sub_im, Complex.mul_im] at heq
  linarith [Real.pi_gt_three]
