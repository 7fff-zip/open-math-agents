import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1

-- Step wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1.H1: hypothesis H1 of reduction wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1
-- H1 := if one factor has domination number 2, then γ(G) * γ(H) ≤ γ(G □ H).

/-!
Vizing's inequality when one factor has domination number two (the case settled by
Barcalkin and German, 1979, through their decomposable graphs).

Say `γ(G) = 2`. Then no vertex of `G` is adjacent to all the others, and a set `A` of minimum
size such that every vertex outside `A` has a non-neighbour in `A` also has the converse
property: every vertex of `A` has a non-neighbour outside `A` (`exists_split`).

Let `D` be a minimum dominating set of `G □ H`. For a vertex `w` of `H` call `w` an `A`-row if
`D` has a vertex `(a, w)` with `a ∈ A`, and a `B`-row if it has one with `a ∉ A`. Let `UA` be the
set of `w` that are neither `A`-rows nor adjacent to an `A`-row, and `UB` likewise. The `A`-rows
together with `UA` dominate `H`, and so do the `B`-rows with `UB`. If `w ∈ UA`, every `(a, w)`
with `a ∈ A` is dominated inside its row by a vertex `(b, w) ∈ D` with `b ∉ A` adjacent to `a`;
one such `b` cannot serve all of `A`, because `b` has a non-neighbour in `A` (`side`). So the row
`w` of `D` has at least as many vertices as the number of the four sets above containing `w`,
and summing over `w` gives `|D| ≥ 2 γ(H)`. The case `γ(H) = 2` follows by the symmetry of the
Cartesian product.
-/

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

namespace OMA.VizingTwo

/-- A dominating set of minimum size exists. -/
lemma exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = dominationNumber G ∧ IsDominatingSet G (S : Set V) := by
  classical
  have hne : {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)}.Nonempty :=
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩
  exact Nat.sInf_mem hne

/-- Every dominating set is at least as large as the domination number. -/
lemma le_card {V : Type} (G : SimpleGraph V) (S : Finset V) (hS : IsDominatingSet G (S : Set V)) :
    dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- The empty graph has domination number zero. -/
lemma eq_zero_of_isEmpty {V : Type} [IsEmpty V] (G : SimpleGraph V) : dominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero (le_card G ∅ fun v => isEmptyElim v)

/-- A graph of domination number two has no vertex adjacent to all others. -/
lemma no_universal {V : Type} [Fintype V] (G : SimpleGraph V) (hG : dominationNumber G = 2)
    (x : V) : ∃ y, y ≠ x ∧ ¬ G.Adj y x := by
  classical
  by_contra h
  push Not at h
  have hdom : IsDominatingSet G (({x} : Finset V) : Set V) := by
    intro v
    by_cases hv : v = x
    · left; simp [hv]
    · right; exact ⟨x, by simp, h v hv⟩
  have := le_card G {x} hdom
  simp at this
  omega

/-- A partition of the vertices in which every vertex has a non-neighbour on the other side. -/
lemma exists_split {V : Type} [Fintype V] (G : SimpleGraph V)
    (hno : ∀ x : V, ∃ y, y ≠ x ∧ ¬ G.Adj y x) :
    ∃ A : Finset V, (∀ y, y ∉ A → ∃ z ∈ A, ¬ G.Adj y z) ∧
      (∀ a ∈ A, ∃ b, b ∉ A ∧ ¬ G.Adj a b) := by
  classical
  let P : Finset V → Prop := fun A => ∀ y, y ∉ A → ∃ z ∈ A, ¬ G.Adj y z
  have hne : (Finset.univ.powerset.filter P).Nonempty :=
    ⟨Finset.univ, by simp [P]⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  have hPA : P A := (Finset.mem_filter.mp hA).2
  refine ⟨A, hPA, ?_⟩
  intro a ha
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxa, hx⟩ := hno a
  have hxA : x ∈ A := by
    by_contra hxA
    exact hx (hcon x hxA).symm
  have hP' : P (A.erase a) := by
    intro y hy
    by_cases hya : y = a
    · subst hya
      exact ⟨x, Finset.mem_erase.mpr ⟨hxa, hxA⟩, fun h => hx h.symm⟩
    · have hyA : y ∉ A := fun h => hy (Finset.mem_erase.mpr ⟨hya, h⟩)
      obtain ⟨z, hzA, hz⟩ := hPA y hyA
      refine ⟨z, Finset.mem_erase.mpr ⟨?_, hzA⟩, hz⟩
      rintro rfl
      exact hz (hcon y hyA).symm
  have hle := hmin (A.erase a) (Finset.mem_filter.mpr ⟨by simp, hP'⟩)
  have hlt := Finset.card_erase_lt_of_mem ha
  omega

/-- One side of the count: if no vertex of the row `w` of `D` lies over `p`, and `w` is not
adjacent to a row containing a vertex over `p`, then the row `w` contains at least two vertices
over the complement of `p`. -/
lemma side {V W : Type} [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hD : IsDominatingSet (G □ H) (D : Set (V × W))) (p : V → Prop) [DecidablePred p]
    (hne : ∃ a, p a) (hQ : ∀ y, ¬ p y → ∃ z, p z ∧ ¬ G.Adj y z) (w : W)
    (hU : ∀ s ∈ D, s.2 = w → ¬ p s.1) (hU2 : ∀ s ∈ D, p s.1 → ¬ H.Adj w s.2) :
    2 ≤ ((D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => ¬ p s.1)).card := by
  have key : ∀ a, p a → ∃ s ∈ D, s.2 = w ∧ ¬ p s.1 ∧ G.Adj a s.1 := by
    intro a ha
    rcases hD (a, w) with h | ⟨s, hs, hadj⟩
    · exact absurd ha (hU (a, w) h rfl)
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨s, hs, h2.symm, hU s hs h2.symm, h1⟩
      · exact absurd h1 (hU2 s hs (by simpa [← h2] using ha))
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨s0, hs0, hs0w, hs0p, -⟩ := key a0 ha0
  by_contra hlt
  push Not at hlt
  have hone := Finset.card_le_one.mp (Nat.le_of_lt_succ hlt)
  obtain ⟨z, hz, hnz⟩ := hQ s0.1 hs0p
  obtain ⟨s, hs, hsw, hsp, hadj⟩ := key z hz
  have hmem : ∀ t ∈ D, t.2 = w → ¬ p t.1 →
      t ∈ (D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => ¬ p s.1) := by
    intro t ht htw htp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht, htw⟩, htp⟩
  have heq := hone s (hmem s hs hsw hsp) s0 (hmem s0 hs0 hs0w hs0p)
  rw [heq] at hadj
  exact hnz hadj.symm

/-- Barcalkin and German: if `γ(G) = 2` then `2 γ(H) ≤ γ(G □ H)`. -/
lemma two_mul_le {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : dominationNumber G = 2) :
    2 * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [eq_zero_of_isEmpty G] at hG
    omega
  obtain ⟨v0⟩ := hV
  obtain ⟨A, hP1, hP2⟩ := exists_split G (no_universal G hG)
  have hAne : ∃ a, a ∈ A := by
    by_cases hv : v0 ∈ A
    · exact ⟨v0, hv⟩
    · obtain ⟨z, hz, -⟩ := hP1 v0 hv
      exact ⟨z, hz⟩
  have hBne : ∃ b, b ∉ A := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, -⟩ := hP2 a ha
    exact ⟨b, hb⟩
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  rw [← hDc]
  -- rows meeting A, rows meeting the complement, and the rows left undominated by them
  let PA : Finset W := Finset.univ.filter (fun w => ∃ s ∈ D, s.2 = w ∧ s.1 ∈ A)
  let PB : Finset W := Finset.univ.filter (fun w => ∃ s ∈ D, s.2 = w ∧ s.1 ∉ A)
  let UA : Finset W := Finset.univ.filter (fun w => w ∉ PA ∧ ∀ w' ∈ PA, ¬ H.Adj w w')
  let UB : Finset W := Finset.univ.filter (fun w => w ∉ PB ∧ ∀ w' ∈ PB, ¬ H.Adj w w')
  have domA : dominationNumber H ≤ PA.card + UA.card := by
    refine le_trans (le_card H (PA ∪ UA) ?_) (Finset.card_union_le _ _)
    intro w
    by_cases h1 : w ∈ PA
    · left; simp [h1]
    · by_cases h2 : ∀ w' ∈ PA, ¬ H.Adj w w'
      · left
        have : w ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        simp [this]
      · right
        push Not at h2
        obtain ⟨w', hw', hadj⟩ := h2
        exact ⟨w', by simp [hw'], hadj⟩
  have domB : dominationNumber H ≤ PB.card + UB.card := by
    refine le_trans (le_card H (PB ∪ UB) ?_) (Finset.card_union_le _ _)
    intro w
    by_cases h1 : w ∈ PB
    · left; simp [h1]
    · by_cases h2 : ∀ w' ∈ PB, ¬ H.Adj w w'
      · left
        have : w ∈ UB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        simp [this]
      · right
        push Not at h2
        obtain ⟨w', hw', hadj⟩ := h2
        exact ⟨w', by simp [hw'], hadj⟩
  -- the count row by row
  have hrow : ∀ w : W,
      (if w ∈ PA then 1 else 0) + (if w ∈ PB then 1 else 0) +
        (if w ∈ UA then 1 else 0) + (if w ∈ UB then 1 else 0) ≤
        (D.filter (fun s : V × W => s.2 = w)).card := by
    intro w
    have hsplit := Finset.card_filter_add_card_filter_not (fun s : V × W => s.1 ∈ A)
      (s := D.filter (fun s : V × W => s.2 = w))
    have hPAc : w ∈ PA → 1 ≤ ((D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => s.1 ∈ A)).card := by
      intro h
      obtain ⟨s, hs, hsw, hsA⟩ := (Finset.mem_filter.mp h).2
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, hsw⟩, hsA⟩⟩
    have hPBc : w ∈ PB → 1 ≤ ((D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => ¬ s.1 ∈ A)).card := by
      intro h
      obtain ⟨s, hs, hsw, hsA⟩ := (Finset.mem_filter.mp h).2
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, hsw⟩, hsA⟩⟩
    have hUAP : w ∈ UA → w ∉ PA := fun h => (Finset.mem_filter.mp h).2.1
    have hUBP : w ∈ UB → w ∉ PB := fun h => (Finset.mem_filter.mp h).2.1
    by_cases hua : w ∈ UA
    · -- the row needs two vertices outside A
      have h2 : 2 ≤ ((D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => ¬ s.1 ∈ A)).card := by
        refine side G H D hD (fun v => v ∈ A) hAne hP1 w ?_ ?_
        · intro s hs hsw hsA
          exact hUAP hua (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hsw, hsA⟩)
        · intro s hs hsA
          exact (Finset.mem_filter.mp hua).2.2 s.2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, rfl, hsA⟩)
      have : w ∉ PA := hUAP hua
      by_cases hub : w ∈ UB
      · have : w ∉ PB := hUBP hub
        simp only [*, if_true, if_false]
        omega
      · simp only [*, if_true, if_false]
        split_ifs <;> omega
    · by_cases hub : w ∈ UB
      · have h2 : 2 ≤ ((D.filter (fun s : V × W => s.2 = w)).filter (fun s : V × W => ¬ ¬ s.1 ∈ A)).card := by
          refine side G H D hD (fun v => ¬ v ∈ A) hBne ?_ w ?_ ?_
          · intro y hy
            obtain ⟨b, hb, hab⟩ := hP2 y (not_not.mp hy)
            exact ⟨b, hb, hab⟩
          · intro s hs hsw hsA
            exact hUBP hub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hsw, hsA⟩)
          · intro s hs hsA
            exact (Finset.mem_filter.mp hub).2.2 s.2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, rfl, hsA⟩)
        simp only [not_not] at h2
        have : w ∉ PB := hUBP hub
        simp only [*, if_true, if_false]
        split_ifs <;> omega
      · simp only [hua, hub, if_false]
        by_cases ha : w ∈ PA <;> by_cases hb : w ∈ PB
        · have := hPAc ha; have := hPBc hb; simp only [ha, hb, if_true]; omega
        · have := hPAc ha; simp only [ha, hb, if_true, if_false]; omega
        · have := hPBc hb; simp only [ha, hb, if_true, if_false]; omega
        · simp only [ha, hb, if_false]; omega
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset W)) => hrow w)
  have hfib : D.card = ∑ w : W, (D.filter (fun s : V × W => s.2 = w)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ x.2))
  rw [← hfib] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  have ePA : ∑ w : W, (if w ∈ PA then 1 else 0) = PA.card := by
    rw [← Finset.card_filter]; congr 1; ext w; simp
  have ePB : ∑ w : W, (if w ∈ PB then 1 else 0) = PB.card := by
    rw [← Finset.card_filter]; congr 1; ext w; simp
  have eUA : ∑ w : W, (if w ∈ UA then 1 else 0) = UA.card := by
    rw [← Finset.card_filter]; congr 1; ext w; simp
  have eUB : ∑ w : W, (if w ∈ UB then 1 else 0) = UB.card := by
    rw [← Finset.card_filter]; congr 1; ext w; simp
  rw [ePA, ePB, eUA, eUB] at hsum
  omega

/-- The domination number does not increase along a graph isomorphism. -/
lemma le_of_iso {X Y : Type} [Fintype X] {G1 : SimpleGraph X} {G2 : SimpleGraph Y}
    (e : G1 ≃g G2) : dominationNumber G2 ≤ dominationNumber G1 := by
  classical
  obtain ⟨S, hSc, hS⟩ := exists_min G1
  rw [← hSc, ← Finset.card_map e.toEquiv.toEmbedding]
  apply le_card
  intro y
  rcases hS (e.symm y) with h | ⟨s, hs, hadj⟩
  · left
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
    exact ⟨e.symm y, h, by simp⟩
  · right
    refine ⟨e s, ?_, ?_⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, rfl⟩
    · have := e.map_adj_iff.mpr hadj
      simpa using this

end OMA.VizingTwo

theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H1 := by
  intro V W _ _ G H h
  rcases h with hG | hH
  · rw [hG]
    exact OMA.VizingTwo.two_mul_le G H hG
  · rw [hH, mul_comm]
    exact le_trans (OMA.VizingTwo.two_mul_le H G hH)
      (OMA.VizingTwo.le_of_iso (SimpleGraph.boxProdComm G H))
