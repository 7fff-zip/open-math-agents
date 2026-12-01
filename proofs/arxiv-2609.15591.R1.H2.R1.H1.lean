import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

/-!
Step H1 of reduction arxiv-2609.15591.R1.H2.R1: squaring transports eigenvalues.

If `μ` is an eigenvalue of the signed adjacency operator `A`, then `μ ^ 2` is an eigenvalue of
`A ^ 2` (`Module.End.HasEigenvalue.pow`). The assumed bound `μ ^ 2 ≤ 4 (d - 1)` then gives
`|μ| ≤ √(4 (d - 1)) = 2 √(d - 1)` (`Real.abs_le_sqrt`). The signing is the one supplied by the
hypothesis, unchanged.
-/

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h2 d hd V _ _ G _ hR hnb
  obtain ⟨σ, hσ, hb⟩ := h2 d hd V G hR hnb
  refine ⟨σ, hσ, fun μ hμ => ?_⟩
  have hsq : μ ^ 2 ≤ 4 * ((d : ℝ) - 1) := hb (μ ^ 2) (hμ.pow 2)
  have h4 : Real.sqrt (4 * ((d : ℝ) - 1)) = 2 * Real.sqrt ((d : ℝ) - 1) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.abs_le_sqrt hsq
