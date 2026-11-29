import OMAStatements.S_mo_251867

-- K2 two ways: one vertex blown up to a 2-clique, or the complete graph on 2 vertices with 1-cliques.
-- They are isomorphic (checked by decide), but Fin 1 and Fin 2 are not.
open OMA.S_mo_251867 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251867.main) := fun h => by
  obtain ⟨⟨e⟩, -⟩ := h 1 2 ⊥ ⊤ (fun _ => 2) (fun _ => 1)
    ⟨⟨⟨fun x => ⟨x.2, 0⟩, fun y => ⟨0, y.1⟩, by decide, by decide⟩, by simp [cliqueJoin]; decide⟩⟩
  simpa using Fintype.card_congr e.toEquiv
