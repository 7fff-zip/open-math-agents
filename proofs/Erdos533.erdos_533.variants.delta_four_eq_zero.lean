import FormalConjectures.ErdosProblems.«533»

/-! The degree sum bounds the size of a largest triangle-free neighborhood. -/

open Filter SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos533.erdos_533.variants.delta_four_eq_zero := by
  intro δ hδ
  refine ⟨2 * δ, by positivity, (eventually_gt_atTop (0 : ℕ)).mono fun n hn G hG he => ?_⟩
  classical
  have hsum : ∑ _v : Fin n, 2 * δ * n ≤ ∑ v : Fin n, (G.degree v : ℝ) := by
    simp [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    nlinarith
  obtain ⟨v, _, hv⟩ := exists_le_of_sum_le (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hsum
  exact ⟨G.neighborFinset v, by simpa using hv,
    by simpa using CliqueFreeOn.of_succ G (hG.cliqueFreeOn (s := Set.univ)) (Set.mem_univ v)⟩
