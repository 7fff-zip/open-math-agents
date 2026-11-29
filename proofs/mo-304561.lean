import OMAStatements.S_mo_304561

open Finset Matrix SimpleGraph OMA.S_mo_304561

private lemma edge_free_of_proper (H : (⊤ : SimpleGraph (Fin 2)).Subgraph)
    (hH : H ≠ ⊤) (i j : Fin 2) : ¬ H.Adj i j := by
  intro hij
  have hne : i ≠ j := by simpa only [SimpleGraph.top_adj] using H.adj_sub hij
  have h01 : H.Adj 0 1 := by
    fin_cases i <;> fin_cases j <;> simp_all [H.adj_symm]
  have hv0 : (0 : Fin 2) ∈ H.verts := H.edge_vert h01
  have hv1 : (1 : Fin 2) ∈ H.verts := H.edge_vert (H.adj_symm h01)
  apply hH
  apply le_antisymm le_top
  constructor
  · intro i _
    fin_cases i
    · exact hv0
    · exact hv1
  · intro i j hadj
    have hne : i ≠ j := (Subgraph.top_adj.mp hadj)
    fin_cases i <;> fin_cases j <;> simp_all [H.adj_symm]

private lemma negative_of_det_neg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdet : (G.adjMatrix ℝ).det < 0) : 0 < inertia G 0 := by
  classical
  let e := (G.isHermitian_adjMatrix ℝ).eigenvalues
  have hneg : ∃ j, e j < 0 := by
    by_contra! h
    have hprod : 0 ≤ ∏ j, e j := Finset.prod_nonneg fun j _ => h j
    have hd := (G.isHermitian_adjMatrix ℝ).det_eq_prod_eigenvalues
    change (G.adjMatrix ℝ).det = ∏ j, e j at hd
    linarith
  obtain ⟨j, hj⟩ := hneg
  unfold inertia
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [if_pos (rfl : (0 : Fin 3) = 0)]⟩⟩

private lemma graph_negative : 0 < inertia (⊤ : SimpleGraph (Fin 2)) 0 := by
  apply negative_of_det_neg
  norm_num [Matrix.det_fin_two, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]

private lemma piece_zero (H : (⊤ : SimpleGraph (Fin 2)).Subgraph) (hH : H ≠ ⊤) :
    subInertia H 0 = 0 := by
  classical
  let := Fintype.ofFinite H.verts
  let := (Classical.decEq H.verts : DecidableEq H.verts)
  let := (Classical.decRel H.coe.Adj : DecidableRel H.coe.Adj)
  have hm : H.coe.adjMatrix ℝ = 0 := by
    ext i j
    simp [adjMatrix_apply, Subgraph.coe_adj, edge_free_of_proper H hH]
  have hE := (H.coe.isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr hm
  change (univ.filter fun j =>
    if (0 : Fin 3) = 0 then (H.coe.isHermitian_adjMatrix ℝ).eigenvalues j < 0
    else if (0 : Fin 3) = 1 then (H.coe.isHermitian_adjMatrix ℝ).eigenvalues j = 0
    else 0 < (H.coe.isHermitian_adjMatrix ℝ).eigenvalues j).card = 0
  simp [hE]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304561.main) := by
  intro h
  obtain ⟨F, _, hproper, hinertia⟩ := h 2 ⊤
  have hsum : ∑ H ∈ F, subInertia H 0 = 0 :=
    Finset.sum_eq_zero fun H hh => piece_zero H (hproper H hh)
  exact (Nat.ne_of_gt graph_negative) ((hinertia 0).trans hsum)
