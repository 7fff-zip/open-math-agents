import OMAStatements.S_mo_215810
import Mathlib

/-! The average is a nonzero constant multiple of the sum, so both polynomials have the same
real roots and the same largest real root: the inequality holds with equality. -/

theorem OMA.solution : type_of% @OMA.S_mo_215810.main := by
  intro V _ _ G _
  unfold OMA.S_mo_215810.maxRoot
  have hc : ((Fintype.card (G.edgeSet → Fin 2) : ℝ))⁻¹ ≠ 0 := by
    have : 0 < Fintype.card (G.edgeSet → Fin 2) := Fintype.card_pos
    positivity
  rw [Polynomial.roots_smul_nonzero _ hc]
