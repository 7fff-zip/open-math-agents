import OMAStatements.S_mo_366033
import Mathlib

private theorem main :
    ∀ (n k : ℕ) (K : AbstractSimplicialComplex (Fin n))
      [DecidablePred (fun s => s ∈ K.faces)],
      let candidates := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
      (candidates.filter (fun s => s ∉ K.faces)).card =
        n.choose (k + 1) - (candidates.filter (fun s => s ∈ K.faces)).card := by
  intro n k K d candidates
  have h := Finset.card_filter_add_card_filter_not (s := candidates) (fun s => s ∈ K.faces)
  have hc : candidates.card = n.choose (k + 1) := by
    simp [candidates, Finset.card_powersetCard]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_366033.main := main
