import OMAStatements.S_wp_goldberg_seymour_conjecture

/-!
# Structural Reduction of the Goldberg–Seymour Conjecture

The Goldberg–Seymour Conjecture (`OMA.S_wp_goldberg_seymour_conjecture.main`, 1973/1979) states
that every finite loopless multigraph `G` with `deg(x) + 1 ≤ k` for all vertices `x` and
`2 * |E(G[S])| ≤ k * (|S| - 1)` for all odd vertex subsets `S` of size at least `3` admits a
proper `k`-edge-coloring.

This reduction proves the following unconditional theorems in Lean 4 before splitting the
remaining problem into two exact, non-overlapping regimes:

1. **Greedy Edge-Coloring Theorem**: Every loopless multigraph in which every edge `e` satisfies
   `deg(u e) + deg(v e) ≤ k + 1` (equivalently, at most `k - 1` other edges share an endpoint
   with `e`) admits a proper `k`-edge-coloring (proved by induction on `numEdges` via edge
   deletion and pigeonhole on `Fin k`).
2. **Sparse Resolution (`numEdges ≤ k`)**: Every loopless multigraph with at most `k` edges admits
   a proper `k`-edge-coloring by assigning each edge a distinct color.
3. **Small-Order Resolution (`numVertices ≤ 3`)**: For `numVertices ≤ 1`, looplessness forces
   `numEdges = 0`; for `numVertices = 2`, every edge is incident to vertex `0`, so
   `numEdges = deg 0 < k`; for `numVertices = 3`, the odd-set density bound on `S = univ` forces
   `2 * numEdges ≤ 2 * k`, hence `numEdges ≤ k`.
4. **Small-Color Resolution (`k ≤ 3`)**: The degree bound `deg(x) + 1 ≤ k` forces
   `deg(u e) + deg(v e) ≤ 2 * (k - 1) ≤ k + 1`, so the Greedy Edge-Coloring Theorem resolves all
   `k ≤ 3` unconditionally.
5. **Exact 2-Way Structural Split** (for `4 ≤ k`, `4 ≤ numVertices`, `k < numEdges`, and
   `∃ e, k + 1 < deg(u e) + deg(v e)`):
   * `H1`: **Simple graphs** (no parallel edges — the Vizing's Theorem 1964 regime).
   * `H2`: **Genuine multigraphs** (at least one pair of parallel edges — the true
     Goldberg–Seymour core).
-/

namespace OMA.R_wp_goldberg_seymour_conjecture_R1

open OMA.S_wp_goldberg_seymour_conjecture

/-- `H1`: Goldberg–Seymour conjecture for **simple graphs** (no parallel edges) with `4 ≤ k`,
`4 ≤ G.numVertices`, `k < G.numEdges`, and at least one edge exceeding the greedy threshold
`deg(u e) + deg(v e) > k + 1`. -/
def H1 : Prop :=
  ∀ (G : LooplessMultigraph) (k : ℕ),
    4 ≤ k →
    4 ≤ G.numVertices →
    k < G.numEdges →
    (∃ e : Fin G.numEdges, k + 1 < G.deg (G.u e) + G.deg (G.v e)) →
    (∀ e₁ e₂ : Fin G.numEdges,
      ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) →
      e₁ = e₂) →
    (∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) →
    (∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) →
    G.HasProperEdgeColoring k

/-- `H2`: Goldberg–Seymour conjecture for **genuine multigraphs** (containing at least one pair
of parallel edges) with `4 ≤ k`, `4 ≤ G.numVertices`, `k < G.numEdges`, and at least one edge
exceeding the greedy threshold `deg(u e) + deg(v e) > k + 1`. -/
def H2 : Prop :=
  ∀ (G : LooplessMultigraph) (k : ℕ),
    4 ≤ k →
    4 ≤ G.numVertices →
    k < G.numEdges →
    (∃ e : Fin G.numEdges, k + 1 < G.deg (G.u e) + G.deg (G.v e)) →
    (∃ e₁ e₂ : Fin G.numEdges, e₁ ≠ e₂ ∧
      ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂))) →
    (∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) →
    (∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) →
    G.HasProperEdgeColoring k

section

/-! ### Part 1: Sparse Multigraphs (`numEdges ≤ k`) -/

private lemma hasProperEdgeColoring_of_numEdges_le (G : LooplessMultigraph) (k : ℕ)
    (hm : G.numEdges ≤ k) : G.HasProperEdgeColoring k := by
  refine ⟨fun e => ⟨e.val, lt_of_lt_of_le e.isLt hm⟩, ?_⟩
  intro _ e₁ e₂ _ _ hne hceq
  have hval : e₁.val = e₂.val := congrArg (Fin.val : Fin k → ℕ) hceq
  exact hne (Fin.ext hval)

/-! ### Part 2: Small-Order Resolution (`numVertices ≤ 3`) -/

private lemma numEdges_eq_zero_of_numVertices_le_one (G : LooplessMultigraph)
    (hn : G.numVertices ≤ 1) : G.numEdges = 0 := by
  by_contra hne
  have hpos : 0 < G.numEdges := Nat.pos_of_ne_zero hne
  let e : Fin G.numEdges := ⟨0, hpos⟩
  have h1 := (G.u e).isLt
  have h2 := (G.v e).isLt
  exact G.loopless e (Fin.ext (by omega))

private lemma numEdges_le_of_numVertices_eq_two (G : LooplessMultigraph) (k : ℕ)
    (hn : G.numVertices = 2)
    (hdeg : ∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) :
    G.numEdges ≤ k := by
  let x0 : Fin G.numVertices := ⟨0, by omega⟩
  have hall : (Finset.univ : Finset (Fin G.numEdges)).filter
      (fun e => G.u e = x0 ∨ G.v e = x0) = Finset.univ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hu : (G.u e).val < 2 := hn ▸ (G.u e).isLt
    have hv : (G.v e).val < 2 := hn ▸ (G.v e).isLt
    have hneq : (G.u e).val ≠ (G.v e).val := fun h => G.loopless e (Fin.ext h)
    by_cases hu0 : (G.u e).val = 0
    · exact Or.inl (Fin.ext hu0)
    · have hv0 : (G.v e).val = 0 := by omega
      exact Or.inr (Fin.ext hv0)
  have hdeg0 : G.deg x0 = G.numEdges := by
    unfold LooplessMultigraph.deg
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hle := hdeg x0
  omega

private lemma numEdges_le_of_numVertices_eq_three (G : LooplessMultigraph) (k : ℕ)
    (hn : G.numVertices = 3)
    (hodd : ∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) :
    G.numEdges ≤ k := by
  have hcard : (Finset.univ : Finset (Fin G.numVertices)).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin, hn]
  have hind : G.inducedEdgeCount Finset.univ = G.numEdges := by
    unfold LooplessMultigraph.inducedEdgeCount
    simp [Finset.card_univ]
  have hbound := hodd Finset.univ (by omega) ⟨1, by omega⟩
  rw [hcard, hind] at hbound
  omega

private lemma hasProperEdgeColoring_of_numVertices_le_three (G : LooplessMultigraph) (k : ℕ)
    (hn : G.numVertices ≤ 3)
    (hdeg : ∀ x : Fin G.numVertices, G.deg x + 1 ≤ k)
    (hodd : ∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) :
    G.HasProperEdgeColoring k := by
  apply hasProperEdgeColoring_of_numEdges_le G k
  by_cases h1 : G.numVertices ≤ 1
  · rw [numEdges_eq_zero_of_numVertices_le_one G h1]; exact Nat.zero_le k
  · by_cases h2 : G.numVertices = 2
    · exact numEdges_le_of_numVertices_eq_two G k h2 hdeg
    · exact numEdges_le_of_numVertices_eq_three G k (by omega) hodd

/-! ### Part 3: Greedy Edge-Coloring Theorem -/

private def deleteLastEdge (G : LooplessMultigraph) {m : ℕ} (hm : G.numEdges = m + 1) :
    LooplessMultigraph where
  numVertices := G.numVertices
  numEdges := m
  u := fun e => G.u ⟨e.val, by omega⟩
  v := fun e => G.v ⟨e.val, by omega⟩
  loopless := fun e => G.loopless ⟨e.val, by omega⟩

private lemma deg_deleteLastEdge_le (G : LooplessMultigraph) {m : ℕ} (hm : G.numEdges = m + 1)
    (x : Fin G.numVertices) :
    (deleteLastEdge G hm).deg x ≤ G.deg x := by
  let emb : Fin m ↪ Fin G.numEdges :=
    ⟨fun e => ⟨e.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin G.numEdges → ℕ) h)⟩
  let S' : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e => G.u (emb e) = x ∨ G.v (emb e) = x)
  let S : Finset (Fin G.numEdges) :=
    (Finset.univ : Finset (Fin G.numEdges)).filter (fun e => G.u e = x ∨ G.v e = x)
  have hsub : S'.map emb ⊆ S := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have hinc := (Finset.mem_filter.mp he').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
  have hdeg' : (deleteLastEdge G hm).deg x = S'.card := rfl
  calc (deleteLastEdge G hm).deg x = S'.card := hdeg'
    _ = (S'.map emb).card := (Finset.card_map emb).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ = G.deg x := rfl

private lemma deg_deleteLastEdge_lt (G : LooplessMultigraph) {m : ℕ} (hm : G.numEdges = m + 1)
    (x : Fin G.numVertices) (hinc : G.incident x ⟨m, by omega⟩) :
    (deleteLastEdge G hm).deg x + 1 ≤ G.deg x := by
  let emb : Fin m ↪ Fin G.numEdges :=
    ⟨fun e => ⟨e.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin G.numEdges → ℕ) h)⟩
  let S' : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e => G.u (emb e) = x ∨ G.v (emb e) = x)
  let S : Finset (Fin G.numEdges) :=
    (Finset.univ : Finset (Fin G.numEdges)).filter (fun e => G.u e = x ∨ G.v e = x)
  let lastE : Fin G.numEdges := ⟨m, by omega⟩
  have hlast_in : lastE ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
  have hlast_not : lastE ∉ S'.map emb := by
    intro hmem
    obtain ⟨e', _, heq⟩ := Finset.mem_map.mp hmem
    have hval : e'.val = m := congrArg (Fin.val : Fin G.numEdges → ℕ) heq
    have := e'.isLt
    omega
  have hsub : insert lastE (S'.map emb) ⊆ S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | hmem
    · exact hlast_in
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map] at hle
  exact hle

private lemma greedy_edge_coloring_aux (k : ℕ) :
    ∀ (m : ℕ) (G : LooplessMultigraph),
      G.numEdges = m →
      (∀ e : Fin G.numEdges, G.deg (G.u e) + G.deg (G.v e) ≤ k + 1) →
      G.HasProperEdgeColoring k := by
  intro m
  induction m with
  | zero =>
    intro G hm _
    refine ⟨fun e => (Nat.not_lt_zero e.val (hm ▸ e.isLt)).elim, ?_⟩
    intro _ e₁ _ _ _ _
    exact (Nat.not_lt_zero e₁.val (hm ▸ e₁.isLt)).elim
  | succ m ih =>
    intro G hm hgreedy
    let G' := deleteLastEdge G hm
    have hgreedy' : ∀ e : Fin G'.numEdges, G'.deg (G'.u e) + G'.deg (G'.v e) ≤ k + 1 := by
      intro e
      have he_lt : e.val < m := e.isLt
      let eG : Fin G.numEdges := ⟨e.val, by omega⟩
      have h1 := deg_deleteLastEdge_le G hm (G.u eG)
      have h2 := deg_deleteLastEdge_le G hm (G.v eG)
      have h3 := hgreedy eG
      exact le_trans (Nat.add_le_add h1 h2) h3
    obtain ⟨c', hc'⟩ := ih G' rfl hgreedy'
    let lastE : Fin G.numEdges := ⟨m, by omega⟩
    let x : Fin G.numVertices := G.u lastE
    let y : Fin G.numVertices := G.v lastE
    let Sx : Finset (Fin m) :=
      (Finset.univ : Finset (Fin m)).filter (fun e => G.u ⟨e.val, by omega⟩ = x ∨ G.v ⟨e.val, by omega⟩ = x)
    let Sy : Finset (Fin m) :=
      (Finset.univ : Finset (Fin m)).filter (fun e => G.u ⟨e.val, by omega⟩ = y ∨ G.v ⟨e.val, by omega⟩ = y)
    let used : Finset (Fin k) := (Sx ∪ Sy).image c'
    have hx_lt : G'.deg x + 1 ≤ G.deg x :=
      deg_deleteLastEdge_lt G hm x (Or.inl rfl)
    have hy_lt : G'.deg y + 1 ≤ G.deg y :=
      deg_deleteLastEdge_lt G hm y (Or.inr rfl)
    have hxy : G.deg x + G.deg y ≤ k + 1 := hgreedy lastE
    have hSx : Sx.card = G'.deg x := rfl
    have hSy : Sy.card = G'.deg y := rfl
    have hused_card : used.card < k := by
      calc used.card ≤ (Sx ∪ Sy).card := Finset.card_image_le
        _ ≤ Sx.card + Sy.card := Finset.card_union_le Sx Sy
        _ = G'.deg x + G'.deg y := by rw [hSx, hSy]
        _ < k := by omega
    have hex_free : ∃ col : Fin k, col ∉ used := by
      by_contra hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := by
        intro col _
        by_contra hnot
        exact hall ⟨col, hnot⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨col, hcol⟩ := hex_free
    let c : Fin G.numEdges → Fin k := fun e =>
      if h : e.val < m then c' ⟨e.val, h⟩ else col
    refine ⟨c, ?_⟩
    intro z e₁ e₂ hz₁ hz₂ hne
    by_cases h1 : e₁.val < m
    · by_cases h2 : e₂.val < m
      · simp only [c, h1, h2, ↓reduceDIte]
        have hne' : (⟨e₁.val, h1⟩ : Fin m) ≠ ⟨e₂.val, h2⟩ := by
          intro heq
          exact hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
        exact hc' z ⟨e₁.val, h1⟩ ⟨e₂.val, h2⟩ hz₁ hz₂ hne'
      · simp only [c, h1, h2, ↓reduceDIte]
        have he2 : e₂ = lastE := by
          apply Fin.ext
          have := e₂.isLt
          dsimp [lastE]
          omega
        subst he2
        intro heq
        apply hcol
        apply Finset.mem_image.mpr
        refine ⟨⟨e₁.val, h1⟩, ?_, heq⟩
        rcases hz₂ with rfl | rfl
        · exact Finset.mem_union_left Sy (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e₁.val, h1⟩ : Fin m), hz₁⟩)
        · exact Finset.mem_union_right Sx (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e₁.val, h1⟩ : Fin m), hz₁⟩)
    · by_cases h2 : e₂.val < m
      · simp only [c, h1, h2, ↓reduceDIte]
        have he1 : e₁ = lastE := by
          apply Fin.ext
          have := e₁.isLt
          dsimp [lastE]
          omega
        subst he1
        intro heq
        apply hcol
        apply Finset.mem_image.mpr
        refine ⟨⟨e₂.val, h2⟩, ?_, heq.symm⟩
        rcases hz₁ with rfl | rfl
        · exact Finset.mem_union_left Sy (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e₂.val, h2⟩ : Fin m), hz₂⟩)
        · exact Finset.mem_union_right Sx (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e₂.val, h2⟩ : Fin m), hz₂⟩)
      · exfalso
        apply hne
        exact Fin.ext (by have := e₁.isLt; have := e₂.isLt; omega)

private lemma greedy_edge_coloring (G : LooplessMultigraph) (k : ℕ)
    (hgreedy : ∀ e : Fin G.numEdges, G.deg (G.u e) + G.deg (G.v e) ≤ k + 1) :
    G.HasProperEdgeColoring k :=
  greedy_edge_coloring_aux k G.numEdges G rfl hgreedy

/-! ### Part 4: Small-Color Resolution (`k ≤ 3`) -/

private lemma hasProperEdgeColoring_of_k_le_three (G : LooplessMultigraph) (k : ℕ)
    (hk : k ≤ 3) (hdeg : ∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) :
    G.HasProperEdgeColoring k := by
  apply greedy_edge_coloring G k
  intro e
  have hu := hdeg (G.u e)
  have hv := hdeg (G.v e)
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_goldberg_seymour_conjecture.main := by
  intro h1 h2 G k hdeg hodd
  by_cases hk : k ≤ 3
  · exact hasProperEdgeColoring_of_k_le_three G k hk hdeg
  · by_cases hn : G.numVertices ≤ 3
    · exact hasProperEdgeColoring_of_numVertices_le_three G k hn hdeg hodd
    · by_cases hm : G.numEdges ≤ k
      · exact hasProperEdgeColoring_of_numEdges_le G k hm
      · by_cases hgreedy : ∀ e : Fin G.numEdges, G.deg (G.u e) + G.deg (G.v e) ≤ k + 1
        · exact greedy_edge_coloring G k hgreedy
        · have hex_heavy : ∃ e : Fin G.numEdges, k + 1 < G.deg (G.u e) + G.deg (G.v e) := by
            by_contra hnone
            apply hgreedy
            intro e
            by_contra hlt
            exact hnone ⟨e, by omega⟩
          by_cases hpar : ∃ e₁ e₂ : Fin G.numEdges, e₁ ≠ e₂ ∧
              ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂))
          · exact h2 G k (by omega) (by omega) (by omega) hex_heavy hpar hdeg hodd
          · have hsimple : ∀ e₁ e₂ : Fin G.numEdges,
                ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂)) →
                e₁ = e₂ := by
              intro e₁ e₂ hsame
              by_contra hne
              exact hpar ⟨e₁, e₂, hne, hsame⟩
            exact h1 G k (by omega) (by omega) (by omega) hex_heavy hsimple hdeg hodd

end OMA.R_wp_goldberg_seymour_conjecture_R1
