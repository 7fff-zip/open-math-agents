import FormalConjectures.ErdosProblems.«1033»

/-! A finite check of the triangle degree sums in the 23-vertex graph used by @LordMike. -/

def G : SimpleGraph (Fin 23) where
  Adj u v := (u.1 < 9) ≠ (v.1 < 9) ∨ 9 ≤ u.1 ∧ u.1 + 7 = v.1 ∨ 9 ≤ v.1 ∧ v.1 + 7 = u.1
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun u v => by unfold G; infer_instance

theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.three_halves := by
  intro h
  obtain ⟨t, ht, hs⟩ := h 23 G (by decide +kernel)
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.1 ht.2
  have bound : ∀ a b c : Fin 23, G.IsNClique 3 {a, b, c} →
      2 * ∑ v ∈ ({a, b, c} : Finset (Fin 23)), G.degree v < 69 := by decide +kernel
  exact (bound a b c ht).not_ge hs
