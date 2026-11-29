import FormalConjectures.WrittenOnTheWallII.Test

-- Problem: Testing Graph Invariants — K4 cvetkovic
-- Upstream: formal-conjectures FormalConjectures/WrittenOnTheWallII/Test.lean:284 (declaration WrittenOnTheWallII.Test.K4_cvetkovic)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

theorem OMA.K4_charpoly :
    ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ).charpoly = (X - C 3) * (X - C (-1)) ^ 3 := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
  ring

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  unfold SimpleGraph.cvetkovic
  rw [OMA.K4_charpoly, roots_mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow 3)).ne_zero,
    roots_pow, roots_X_sub_C, roots_X_sub_C]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_nsmul, Multiset.filter_singleton]
