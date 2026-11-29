import OMAStatements.S_arxiv_2201_04225

namespace OMA.P_arxiv_2201_04225

open OMA.S_arxiv_2201_04225

/-- A vertex far from something in `G` is within distance 2 of everything in `Gᶜ`. -/
theorem compl_close {V : Type*} (G : SimpleGraph V) (v x : V) (hx : 3 ≤ G.edist x v)
    (y : V) : Gᶜ.edist y v ≤ 2 := by
  have hxv : x ≠ v := by
    rintro rfl; simp at hx
  have hnadj : ¬ G.Adj x v := by
    intro h; rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at hx; norm_num at hx
  by_cases hyv : y = v
  · subst hyv; simp
  by_cases hadj : G.Adj y v
  · -- path y - x - v in the complement
    have hyx : y ≠ x := by rintro rfl; exact hnadj hadj
    have h1 : ¬ G.Adj y x := by
      intro h
      have : G.edist x v ≤ 2 := by
        have := G.edist_triangle (u := x) (v := y) (w := v)
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr h.symm,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at this
        simpa [one_add_one_eq_two] using this
      exact absurd (hx.trans this) (by norm_num)
    have a1 : Gᶜ.Adj y x := by
      rw [SimpleGraph.compl_adj]; exact ⟨hyx, h1⟩
    have a2 : Gᶜ.Adj x v := by
      rw [SimpleGraph.compl_adj]; exact ⟨hxv, hnadj⟩
    have := Gᶜ.edist_triangle (u := y) (v := x) (w := v)
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr a1, SimpleGraph.edist_eq_one_iff_adj.mpr a2] at this
    simpa [one_add_one_eq_two] using this
  · have a : Gᶜ.Adj y v := by rw [SimpleGraph.compl_adj]; exact ⟨hyv, hadj⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr a]; norm_num

theorem disj {V : Type*} (G : SimpleGraph V) : Disjoint (farSet G) (farSet Gᶜ) := by
  rw [Set.disjoint_left]
  rintro v ⟨x, hx⟩ ⟨y, hy⟩
  have := compl_close G v x hx y
  exact absurd (hy.trans this) (by norm_num)

theorem main_proof : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (farSet G).ncard + (farSet Gᶜ).ncard ≤ n := by
  intro n G
  rw [← Set.ncard_union_eq (disj G)]
  calc (farSet G ∪ farSet Gᶜ).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = n := by simp [Set.ncard_univ]

end OMA.P_arxiv_2201_04225

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04225.main :=
  OMA.P_arxiv_2201_04225.main_proof
