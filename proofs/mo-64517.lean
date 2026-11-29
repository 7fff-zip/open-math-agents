import OMAStatements.S_mo_64517

namespace OMA.P_mo_64517

instance : TopologicalSpace (Fin 3) := ⊥

instance : DiscreteTopology (Fin 3) := ⟨rfl⟩

instance : ContinuousConstSMul (Equiv.Perm (Fin 3)) (Fin 3) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

end OMA.P_mo_64517

theorem OMA.solution : type_of% @OMA.S_mo_64517.main := by
  intro H
  have h := H (Equiv.Perm (Fin 3)) (Fin 3) 0 (Equiv.swap 1 2)
    (by decide)
    (by
      rw [nhds_discrete, Filter.eventually_pure]
      decide)
  exact absurd h (by decide)
