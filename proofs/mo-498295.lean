import OMAStatements.S_mo_498295
import Mathlib

private theorem main :
    let G := SimpleGraph.starGraph (0 : Fin 5)
    let good := fun (w : G.Walk 1 2) =>
      w.length = 4 ∧
        ¬ ∃ (a b : Fin 5) (p : G.Walk a b),
          p.IsPath ∧ p.length = 2 ∧ w.support.toFinset ⊆ p.support.toFinset
    G.IsAcyclic ∧ ∃ w₁ w₂ : G.Walk 1 2,
      w₁.support = [1, 0, 3, 0, 2] ∧ w₂.support = [1, 0, 4, 0, 2] ∧
      w₁ ≠ w₂ ∧ good w₁ ∧ good w₂ := by
  intro G good
  let w₁ : G.Walk 1 2 :=
    .cons (u := 1) (v := 0) (by decide)
      (.cons (v := 3) (by decide) (.cons (v := 0) (by decide) (.cons (by decide) .nil)))
  let w₂ : G.Walk 1 2 :=
    .cons (u := 1) (v := 0) (by decide)
      (.cons (v := 4) (by decide) (.cons (v := 0) (by decide) (.cons (by decide) .nil)))
  have hgood (w : G.Walk 1 2) (hl : w.length = 4) (hc : w.support.toFinset.card = 4) :
      good w := by
    refine ⟨hl, ?_⟩
    rintro ⟨a, b, p, _, hp, hsub⟩
    have hi := Finset.card_le_card hsub
    have hj := List.toFinset_card_le p.support
    rw [p.length_support, hp] at hj
    omega
  refine ⟨SimpleGraph.isAcyclic_starGraph _, w₁, w₂, rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have hs := congrArg SimpleGraph.Walk.support h
    change ([1, 0, 3, 0, 2] : List (Fin 5)) = [1, 0, 4, 0, 2] at hs
    exact (by decide : ([1, 0, 3, 0, 2] : List (Fin 5)) ≠ [1, 0, 4, 0, 2]) hs
  · exact hgood w₁ rfl (by decide)
  · exact hgood w₂ rfl (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_498295.main := main
