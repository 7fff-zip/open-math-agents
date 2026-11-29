import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2.H3

A unitary perfect number `n` is positive and its unitary divisor sum is `2 * n`; that sum equals
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`. Both facts are the lemmas
`sum_udiv_of_isUnitaryPerfect` and `sum_udiv_eq_prod` of the merged reduction
`reductions/Erdos1052.erdos_1052.R2.lean` (ubuwaits, with lemmas from adammcarter), which is in scope
through this step's import chain.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  refine ⟨hpos, ?_⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hsum
