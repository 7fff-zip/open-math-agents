import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1

/-! The cut condition rules out two triangles sharing a center with four distinct leaves. -/

open Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1.H2 := by
  intro n G inst _ hn _ _ deg edge matching _ common _ cut _ bow
  obtain ⟨v, a, b, c, d, va, vb, ab, vc, vd, cd, hca, hcb⟩ := bow
  exfalso
  have uniq (x : Fin n) (vx : G.Adj v x) (dx : G.Adj d x) : c = x := by
    apply card_le_one_iff.mp (common v d vd.ne)
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr vc, (G.mem_neighborFinset ..).mpr cd.symm⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr vx, (G.mem_neighborFinset ..).mpr dx⟩
  have had : a ≠ d := fun h => hcb (uniq b vb (h ▸ ab))
  have hbd : b ≠ d := fun h => hca (uniq a va (h ▸ ab.symm))
  let L : Finset (Fin n) := {a, b, c, d}
  have sizeL : L.card = 4 := by simp [L, ab.ne, Ne.symm hca, had, Ne.symm hcb, hbd, cd.ne]
  have sub : L ⊆ G.neighborFinset v := by
    intro x hx
    simp only [L, mem_insert, mem_singleton] at hx
    apply (G.mem_neighborFinset ..).mpr
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have lower := card_le_card sub
  rw [G.card_neighborFinset_eq_degree, sizeL] at lower
  have four : G.degree v = 4 := by rcases deg v with h | h <;> omega
  have eqL : L = G.neighborFinset v :=
    eq_of_subset_of_card_le sub (by rw [G.card_neighborFinset_eq_degree, sizeL, four])
  have cubic {x} (hx : G.Adj v x) : G.degree x = 3 :=
    (edge hx).resolve_left (by omega)
  let C := insert v (G.neighborFinset v)
  have center : v ∈ C := mem_insert_self ..
  have leaf {x} (hx : G.Adj v x) : x ∈ C :=
    mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hx)
  have mate {x y z} (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y)
      (xz : G.Adj x z) (hz : G.degree z = 3) : z ∈ C := by
    have e : z = y := by
      apply card_le_one_iff.mp (matching x (cubic vx)).le
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr xz, hz⟩
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr xy, cubic vy⟩
    exact e ▸ leaf vy
  have closed : ∀ ⦃x z⦄, x ∈ C → G.Adj x z → G.degree z = 3 → z ∈ C := by
    intro x z hx xz hz
    rcases mem_insert.mp hx with rfl | hx
    · exact leaf xz
    rw [← eqL] at hx
    simp only [L, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mate va vb ab xz hz
    · exact mate vb va ab.symm xz hz
    · exact mate vc vd cd xz hz
    · exact mate vd vc cd.symm xz hz
  have outside : ∃ x, x ∉ C := by
    by_contra! hall
    have he : C = univ := eq_univ_of_forall hall
    have h := card_insert_le v (G.neighborFinset v)
    change C.card ≤ _ at h
    rw [he, card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree, four] at h
    omega
  obtain ⟨w, hw, hw4, many⟩ := cut C ⟨v, center⟩ outside closed
  have bound : G.neighborFinset w ∩ C ⊆ G.neighborFinset w ∩ G.neighborFinset v := by
    intro x hx
    obtain ⟨wx, xc⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨wx, ?_⟩
    rcases mem_insert.mp xc with rfl | h
    · exact (hw (leaf ((G.mem_neighborFinset ..).mp wx).symm)).elim
    · exact h
  have few := (card_le_card bound).trans (common w v (fun e => hw (e ▸ center)))
  omega
