import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdisj
  classical
  let e : Fin M.card ≃ M := M.equivFin.symm
  -- two packed edges sharing a vertex are the same edge
  have key : ∀ i j : Fin M.card, ∀ x : V,
      x ∈ ({(e i).1.1, (e i).1.2} : Set V) → x ∈ ({(e j).1.1, (e j).1.2} : Set V) → i = j := by
    intro i j x hi hj
    by_contra h
    have hne' : (e i).1 ≠ (e j).1 := fun h' => h (e.injective (Subtype.ext h'))
    exact Set.disjoint_left.mp (hdisj _ (e i).2 _ (e j).2 hne') hi hj
  refine ⟨fun j => (e j).1.1, fun j => (e j).1.2, ?_, fun j => (e j).2⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  cases a <;> cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at h
  · have hij : i = j := key i j _ (Or.inr rfl) (Or.inr (Set.mem_singleton_iff.mpr h))
    rw [hij]
  · have hij : i = j := key i j _ (Or.inr rfl) (Or.inl h)
    subst hij
    exact absurd h.symm (hne _ (e i).2)
  · have hij : i = j := key i j _ (Or.inl rfl) (Or.inr (Set.mem_singleton_iff.mpr h))
    subst hij
    exact absurd h (hne _ (e i).2)
  · have hij : i = j := key i j _ (Or.inl rfl) (Or.inl h)
    rw [hij]
