import OMAStatements.S_mo_437641
import Mathlib

/-! Disproof: in the two-element lattice `Bool` take `s = 1` (its only complement is `0`) and
`A = {1}`. Then `A ∪ {0} = {0, 1}` spans, but `inf A = 1 ≠ 0`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437641.main) := by
  intro h
  have hd : Disjoint ({true} : Set Bool) (OMA.S_mo_437641.compls true ∪ {⊥}) := by
    rw [Set.disjoint_singleton_left]
    rintro (hc | hc)
    · have := hc.inf_eq_bot
      simp at this
    · simp at hc
  have := (h Bool true {true} hd).mpr
  have h2 : OMA.S_mo_437641.Spans (({true} : Set Bool) ∪ {⊥}) := by
    constructor
    · apply le_antisymm _ bot_le
      exact sInf_le (by simp)
    · apply le_antisymm le_top
      exact le_sSup (by simp)
  have h3 := (this h2).1
  rw [sInf_singleton] at h3
  exact absurd h3 (by decide)
