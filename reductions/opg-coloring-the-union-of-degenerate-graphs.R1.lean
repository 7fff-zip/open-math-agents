import OMAStatements.S_opg_coloring_the_union_of_degenerate_graphs

-- Reduction opg-coloring-the-union-of-degenerate-graphs.R1 of Coloring the union of degenerate graphs
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of Tarsi's conjecture on coloring the union of a 1-degenerate and a 2-degenerate graph

The conjecture asks whether `G₁ ⊔ G₂` is 5-colorable whenever `G₁` is 1-degenerate (a forest)
and `G₂` is 2-degenerate.

This reduction proves the following directly (with no sorry):
* Degeneracy elimination ordering and sharp edge-count bounds:
  `|E(G₁)| ≤ n - 1`, `|E(G₂)| ≤ 2n - 3`, so `|E(G₁ ⊔ G₂)| ≤ 3n - 4` for `n ≥ 2`.
* Reduction to a minimum-order counterexample: edge-disjoint (`Disjoint G₁ G₂`), vertex-6-critical,
  2-connected, minimum degree `≥ 5`, `G₁.maxDegree ≥ 3`, `G₂.maxDegree ≥ 4`, and `n ≥ 8`.
* Impossibility of an 11-vertex Ore-composition of two `K₆`s being the union of a 1-degenerate
  graph and a 2-degenerate graph (via a 2-degeneracy elimination ordering argument).

Combined with two published theorems from chromatic graph theory, this pushes any minimal
counterexample to at least 12 vertices:
* `H1` (known, Dirac 1957): every vertex-6-critical graph on `n ≥ 7` vertices satisfies
  `2 |E(G)| ≥ 5n + 3` (eliminating `n ≤ 10` and forcing `|E(G)| = 29` at `n = 11`).
* `H2` (known, Kostochka-Yancey 2014, Theorem 4): every vertex-6-critical graph on 11 vertices
  with 29 edges is an Ore-composition of two copies of `K₆` (eliminating `n = 11`).
* `H3` (open core): the 5-colorability conjecture restricted to vertex-6-critical, 2-connected,
  edge-disjoint unions on `n ≥ 12` vertices with `δ ≥ 5`, `Δ(G₁) ≥ 3`, `Δ(G₂) ≥ 4`, and
  `2 |E| ≥ 5n + 3`.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1

open SimpleGraph OMA.S_opg_coloring_the_union_of_degenerate_graphs

/-- Dirac's Theorem (1957) for 6-critical graphs: every vertex-6-critical graph on at least 7
vertices satisfies `5 * |V(G)| + 3 ≤ 2 * |E(G)|`.
Citation: G. A. Dirac, A theorem of R. L. Brooks and a conjecture of H. Hadwiger,
Proc. London Math. Soc. (3) 7 (1957), 161-195. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ Fintype.card V →
    ¬ G.Colorable 5 →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) →
    5 * Fintype.card V + 3 ≤ 2 * G.edgeFinset.card

/-- Kostochka-Yancey (2014) equality characterization at k = 6, n = 11: every vertex-6-critical
graph on 11 vertices with 29 edges is an Ore-composition of two copies of K_6. In particular, its
vertex set partitions into a 6-set A (inducing K_6 - xy, sum of internal degrees 28) and a 5-set B
with no edges between A \ {x, y} and B, and no vertex of B adjacent to both x and y.
Citation: A. Kostochka and M. Yancey, Ore's Conjecture on color-critical graphs is almost true,
J. Combin. Theory Ser. B 109 (2014), 73-101, Theorem 4. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 11 →
    G.edgeFinset.card = 29 →
    ¬ G.Colorable 5 →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) →
    ∃ (A B : Finset V) (x y : V),
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = 6 ∧ B.card = 5 ∧
      x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (∑ u ∈ A, (A.filter fun w => G.Adj u w).card = 28) ∧
      (∀ a ∈ A, a ≠ x → a ≠ y → ∀ b ∈ B, ¬ G.Adj a b) ∧
      (∀ b ∈ B, ¬ (G.Adj b x ∧ G.Adj b y))

/-- The open core: every vertex-6-critical, 2-connected, edge-disjoint union of a 1-degenerate
graph G₁ (with maxDegree ≥ 3) and a 2-degenerate graph G₂ (with maxDegree ≥ 4) on at least 12
vertices with minimum degree at least 5 and 2 * |E| ≥ 5 * |V| + 3 is 5-colorable. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    12 ≤ Fintype.card V →
    IsDegenerate G₁ 1 →
    IsDegenerate G₂ 2 →
    Disjoint G₁ G₂ →
    (G₁ ⊔ G₂).Connected →
    (∀ v : V, ((G₁ ⊔ G₂).induce {u : V | u ≠ v}).Connected) →
    (∀ v : V, 5 ≤ (G₁ ⊔ G₂).degree v) →
    3 ≤ G₁.maxDegree →
    4 ≤ G₂.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (G₁ ⊔ G₂).edgeFinset.card →
    (∀ v : V, ((G₁ ⊔ G₂).induce {u : V | u ≠ v}).Colorable 5) →
    (G₁ ⊔ G₂).Colorable 5

lemma isDegenerate_of_le {V : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k : ℕ}
    (hle : G₁ ≤ G₂) (h : IsDegenerate G₂ k) : IsDegenerate G₁ k := by
  intro S hS
  obtain ⟨v, hv, hcard⟩ := h S hS
  refine ⟨v, hv, le_trans ?_ hcard⟩
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hle hw.2⟩

lemma isDegenerate_comap_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ≃ V) {k : ℕ}
    [DecidableRel (G.comap e).Adj] (h : IsDegenerate G k) :
    IsDegenerate (G.comap e) k := by
  intro S hS
  have hS' : (S.image e).Nonempty := hS.image e
  obtain ⟨v, hv, hcard⟩ := h (S.image e) hS'
  obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨u, huS, ?_⟩
  have hcard_eq : (S.filter fun w => (G.comap e).Adj u w).card =
      ((S.image e).filter fun w => G.Adj (e u) w).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
      exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
    · intro w₁ _ w₂ _ heq
      exact e.injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      obtain ⟨⟨w, hwS, rfl⟩, hadj⟩ := hy
      exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj⟩, rfl⟩
  rw [hcard_eq]
  exact hcard

lemma isDegenerate_induce {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) {k : ℕ}
    [DecidableRel (G.induce s).Adj] (h : IsDegenerate G k) :
    IsDegenerate (G.induce s) k := by
  intro S hS
  have hS' : (S.image Subtype.val).Nonempty := hS.image Subtype.val
  obtain ⟨v, hv, hcard⟩ := h (S.image Subtype.val) hS'
  obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨u, huS, ?_⟩
  have hcard_eq : (S.filter fun w => (G.induce s).Adj u w).card =
      ((S.image Subtype.val).filter fun w => G.Adj u.1 w).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
      exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
    · intro w₁ _ w₂ _ heq
      exact Subtype.ext heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      obtain ⟨⟨w, hwS, rfl⟩, hadj⟩ := hy
      exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj⟩, rfl⟩
  rw [hcard_eq]
  exact hcard

lemma exists_degeneracy_order_aux :
    ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
      Fintype.card V = n → IsDegenerate G k →
      ∃ e : V ≃ Fin n,
        ∀ v : V, (Finset.univ.filter fun w => G.Adj v w ∧ e v < e w).card ≤ k := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ k hcard _
    refine ⟨Fintype.equivFinOfCardEq hcard, fun v => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
  | succ n ih =>
    intro V _ _ G _ k hcard hdeg
    have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, _, hv₀⟩ := hdeg Finset.univ hne
    let s : Set V := {u : V | u ≠ v₀}
    have hcard_sub : Fintype.card s = n := by
      change Fintype.card {u : V // u ≠ v₀} = n
      have h1 : Fintype.card {u : V // u ≠ v₀} = (Finset.univ.erase v₀).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext u
        simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
      omega
    have hdeg_sub : IsDegenerate (G.induce s) k := isDegenerate_induce G s hdeg
    obtain ⟨e', he'⟩ := ih s (G.induce s) hcard_sub hdeg_sub
    let toF : V → Fin (n + 1) := fun v =>
      if h : v = v₀ then 0 else (e' ⟨v, h⟩).succ
    let invF : Fin (n + 1) → V :=
      Fin.cases v₀ (fun i => (e'.symm i).1)
    have hleft : Function.LeftInverse invF toF := by
      intro v
      dsimp only [toF, invF]
      split_ifs with h
      · simp [h]
      · simp
    have hright : Function.RightInverse invF toF := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [toF, invF]
      · intro j
        have hne' : (e'.symm j).1 ≠ v₀ := (e'.symm j).2
        simp [toF, invF, hne']
    let e : V ≃ Fin (n + 1) := ⟨toF, invF, hleft, hright⟩
    refine ⟨e, fun v => ?_⟩
    by_cases hv : v = v₀
    · subst hv
      refine le_trans ?_ hv₀
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
    · have hcard_eq : (Finset.univ.filter fun w => G.Adj v w ∧ e v < e w).card =
          (Finset.univ.filter fun w : s =>
            (G.induce s).Adj ⟨v, hv⟩ w ∧ e' ⟨v, hv⟩ < e' w).card := by
        refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          intro hweq
          have h0 : e w = 0 := by simp [e, toF, hweq]
          rw [h0] at hw
          exact Fin.not_lt_zero _ hw.2
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hwne : w ≠ v₀ := by
            intro hweq
            have h0 : e w = 0 := by simp [e, toF, hweq]
            rw [h0] at hw
            exact Fin.not_lt_zero _ hw.2
          have hlt : (e' ⟨v, hv⟩).succ < (e' ⟨w, hwne⟩).succ := by
            simpa [e, toF, hv, hwne] using hw.2
          exact ⟨hw.1, Fin.succ_lt_succ_iff.mp hlt⟩
        · intro w₁ _ w₂ _ heq
          exact congrArg Subtype.val heq
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨w.1, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hw.1, ?_⟩
          have hwne : w.1 ≠ v₀ := w.2
          have hlt : (e' ⟨v, hv⟩).succ < (e' w).succ := Fin.succ_lt_succ_iff.mpr hw.2
          simpa [e, toF, hv, hwne] using hlt
      rw [hcard_eq]
      exact he' ⟨v, hv⟩

lemma exists_degeneracy_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : IsDegenerate G k) :
    ∃ e : V ≃ Fin (Fintype.card V),
      ∀ v : V, (Finset.univ.filter fun w => G.Adj v w ∧ e v < e w).card ≤ k :=
  exists_degeneracy_order_aux (Fintype.card V) V G rfl hdeg

lemma sum_filter_eq_card_product {V : Type*} [DecidableEq V] (S : Finset V)
    (P : V → V → Prop) [DecidableRel P] :
    (∑ u ∈ S, (S.filter fun w => P u w).card) =
      ((S ×ˢ S).filter fun p => P p.1 p.2).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

lemma sum_filter_adj_eq_twice_oriented {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (S : Finset V) :
    (∑ u ∈ S, (S.filter fun w => G.Adj u w).card) =
      2 * (∑ u ∈ S, (S.filter fun w => G.Adj u w ∧ e u < e w).card) := by
  have hpart : ∀ u ∈ S,
      (S.filter fun w => G.Adj u w).card =
        (S.filter fun w => G.Adj u w ∧ e u < e w).card +
        (S.filter fun w => G.Adj u w ∧ e w < e u).card := by
    intro u _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hw, hadj⟩
        have hne : e u ≠ e w := fun h => G.ne_of_adj hadj (e.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hw, hadj, hlt⟩
        · exact Or.inr ⟨hw, hadj, hgt⟩
      · rintro (⟨hw, hadj, _⟩ | ⟨hw, hadj, _⟩) <;> exact ⟨hw, hadj⟩
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2.2 h2.2.2
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [sum_filter_eq_card_product S (fun u w => G.Adj u w ∧ e w < e u),
      sum_filter_eq_card_product S (fun u w => G.Adj u w ∧ e u < e w)]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2.1, hp.2.2⟩
  · intro p₁ _ p₂ _ heq
    ext <;> simp_all
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, G.adj_symm hq.2.1, hq.2.2⟩,
      rfl⟩

lemma sum_oriented_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V))
    (he : ∀ v : V, (Finset.univ.filter fun w => G.Adj v w ∧ e v < e w).card ≤ 1)
    (S : Finset V) (hS : 1 ≤ S.card) :
    (∑ u ∈ S, (S.filter fun w => G.Adj u w ∧ e u < e w).card) ≤ S.card - 1 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁S, hu₁max⟩ := Finset.exists_max_image S e hSne
  rw [← Finset.add_sum_erase _ _ hu₁S]
  have hzero : (S.filter fun w => G.Adj u₁ w ∧ e u₁ < e w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw ⟨_, hlt⟩
    exact not_lt.mpr (hu₁max w hw) hlt
  rw [hzero, zero_add]
  have hbound : ∑ u ∈ S.erase u₁, (S.filter fun w => G.Adj u w ∧ e u < e w).card ≤
      ∑ _u ∈ S.erase u₁, 1 := by
    refine Finset.sum_le_sum fun u _ => le_trans ?_ (he u)
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  refine hbound.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu₁S]

lemma sum_oriented_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V))
    (he : ∀ v : V, (Finset.univ.filter fun w => G.Adj v w ∧ e v < e w).card ≤ 2)
    (S : Finset V) (hS : 2 ≤ S.card) :
    (∑ u ∈ S, (S.filter fun w => G.Adj u w ∧ e u < e w).card) ≤ 2 * S.card - 3 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁S, hu₁max⟩ := Finset.exists_max_image S e hSne
  have hS1ne : (S.erase u₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu₁S]
    omega
  obtain ⟨u₂, hu₂S1, hu₂max⟩ := Finset.exists_max_image (S.erase u₁) e hS1ne
  rw [← Finset.add_sum_erase _ _ hu₁S, ← Finset.add_sum_erase _ _ hu₂S1]
  have hzero : (S.filter fun w => G.Adj u₁ w ∧ e u₁ < e w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw ⟨_, hlt⟩
    exact not_lt.mpr (hu₁max w hw) hlt
  have hone : (S.filter fun w => G.Adj u₂ w ∧ e u₂ < e w).card ≤ 1 := by
    have hsub : (S.filter fun w => G.Adj u₂ w ∧ e u₂ < e w) ⊆ {u₁} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
      by_contra hne
      have hw1 : w ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hne, hw.1⟩
      exact not_lt.mpr (hu₂max w hw1) hw.2.2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hrest : ∑ u ∈ (S.erase u₁).erase u₂, (S.filter fun w => G.Adj u w ∧ e u < e w).card ≤
      ∑ _u ∈ (S.erase u₁).erase u₂, 2 := by
    refine Finset.sum_le_sum fun u _ => le_trans ?_ (he u)
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu₂S1,
      Finset.card_erase_of_mem hu₁S] at hrest
  omega

lemma edge_bound_degenerate_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 1) (hcard : 1 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  obtain ⟨e, he⟩ := exists_degeneracy_order G hdeg
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hdeg_eq : (∑ v : V, G.degree v) =
      ∑ u ∈ (Finset.univ : Finset V), (Finset.univ.filter fun w => G.Adj u w).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg_eq, sum_filter_adj_eq_twice_oriented G e Finset.univ] at h2
  have hle := sum_oriented_le_one G e he Finset.univ (by simpa using hcard)
  simp only [Finset.card_univ] at hle
  omega

lemma edge_bound_degenerate_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (hcard : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  obtain ⟨e, he⟩ := exists_degeneracy_order G hdeg
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hdeg_eq : (∑ v : V, G.degree v) =
      ∑ u ∈ (Finset.univ : Finset V), (Finset.univ.filter fun w => G.Adj u w).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg_eq, sum_filter_adj_eq_twice_oriented G e Finset.univ] at h2
  have hle := sum_oriented_le_two G e he Finset.univ (by simpa using hcard)
  simp only [Finset.card_univ] at hle
  omega

lemma edge_bound_union {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h1 : IsDegenerate G₁ 1) (h2 : IsDegenerate G₂ 2) (hcard : 2 ≤ Fintype.card V) :
    (G₁ ⊔ G₂).edgeFinset.card ≤ 3 * Fintype.card V - 4 := by
  have hb1 := edge_bound_degenerate_1 G₁ h1 (by omega)
  have hb2 := edge_bound_degenerate_2 G₂ h2 hcard
  have hsub : (G₁ ⊔ G₂).edgeFinset ⊆ G₁.edgeFinset ∪ G₂.edgeFinset := by
    intro e he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union,
      Finset.mem_union] at he ⊢
    exact he
  have hle : (G₁ ⊔ G₂).edgeFinset.card ≤ G₁.edgeFinset.card + G₂.edgeFinset.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma colorable_induce_of_subset {V : Type*} (G : SimpleGraph V) {s t : Set V}
    (hst : s ⊆ t) {k : ℕ} (hc : (G.induce t).Colorable k) :
    (G.induce s).Colorable k := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨fun x => f ⟨x.1, hst x.2⟩, fun {x y} hxy => f.valid hxy⟩⟩

lemma colorable_comap_equiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {k : ℕ} :
    (G.comap e).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun v => f (e.symm v), fun {u v} huv => f.valid ?_⟩⟩
    simpa [SimpleGraph.comap_adj] using huv
  · rintro ⟨f⟩
    exact ⟨⟨fun w => f (e w), fun {u v} huv => f.valid huv⟩⟩

lemma colorable_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hcard : Fintype.card V ≤ k) : G.Colorable k := by
  let e := Fintype.equivFin V
  refine ⟨⟨fun v => ⟨(e v).1, lt_of_lt_of_le (e v).2 hcard⟩, fun {u v} huv heq => ?_⟩⟩
  have h1 : (e u).1 = (e v).1 := by simpa using congrArg Fin.val heq
  exact G.ne_of_adj huv (e.injective (Fin.ext h1))

lemma min_degree_ge_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) :
    ∀ v : V, 5 ≤ G.degree v := by
  intro v
  by_contra hlt
  push Not at hlt
  obtain ⟨f⟩ := hcrit v
  let used : Finset (Fin 5) :=
    (G.neighborFinset v).attach.image fun w =>
      f ⟨w.1, (G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2)).symm⟩
  have hcard : used.card < 5 := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree]
    exact hlt
  have hne : (Finset.univ \ used).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c0, hc0⟩ := hne
  have hc0_not : c0 ∉ used := (Finset.mem_sdiff.mp hc0).2
  apply hnc
  refine ⟨⟨fun u => if h : u = v then c0 else f ⟨u, h⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact absurd rfl (G.ne_of_adj hxy)
  · subst hx
    simp only [dif_pos, dif_neg hy]
    intro heq
    apply hc0_not
    rw [heq]
    exact Finset.mem_image.mpr
      ⟨⟨y, (G.mem_neighborFinset x y).mpr hxy⟩, Finset.mem_attach _ _, rfl⟩
  · subst hy
    simp only [dif_neg hx, dif_pos]
    intro heq
    apply hc0_not
    rw [← heq]
    exact Finset.mem_image.mpr
      ⟨⟨x, (G.mem_neighborFinset y x).mpr (G.adj_symm hxy)⟩, Finset.mem_attach _ _, rfl⟩
  · simp only [dif_neg hx, dif_neg hy]
    exact f.valid hxy

lemma connected_of_critical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) :
    G.Connected := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnc ⟨⟨fun v => (IsEmpty.elim h v), fun {u} => IsEmpty.elim h u⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u₀ v₀ => ?_) hne
  by_contra hnr
  classical
  let C : Set V := {w : V | G.Reachable u₀ w}
  have huC : u₀ ∈ C := SimpleGraph.Reachable.refl u₀
  have hvC : v₀ ∉ C := hnr
  have hsub1 : C ⊆ {u : V | u ≠ v₀} := by
    intro w hw heq
    exact hvC (heq ▸ hw)
  have hsub2 : Cᶜ ⊆ {u : V | u ≠ u₀} := by
    intro w hw heq
    exact hw (heq ▸ huC)
  have hc1 : (G.induce C).Colorable 5 := colorable_induce_of_subset G hsub1 (hcrit v₀)
  have hc2 : (G.induce Cᶜ).Colorable 5 := colorable_induce_of_subset G hsub2 (hcrit u₀)
  obtain ⟨f1⟩ := hc1
  obtain ⟨f2⟩ := hc2
  apply hnc
  refine ⟨⟨fun w => if h : w ∈ C then f1 ⟨w, h⟩ else f2 ⟨w, h⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simp only [dif_pos hx, dif_pos hy]
    exact f1.valid hxy
  · exact absurd (hx.trans hxy.reachable) hy
  · exact absurd (hy.trans (G.adj_symm hxy).reachable) hx
  · simp only [dif_neg hx, dif_neg hy]
    exact f2.valid hxy

lemma two_connected_of_critical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V)
    (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) :
    ∀ v : V, (G.induce {u : V | u ≠ v}).Connected := by
  intro v
  let H := G.induce {u : V | u ≠ v}
  have hne : Nonempty ↑({u : V | u ≠ v} : Set V) := by
    have h1 : (Finset.univ.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    obtain ⟨w, hw⟩ := h1
    exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne
  by_contra hnr
  classical
  let C : Set V := {u : V | ∃ h : u ≠ v, H.Reachable a ⟨u, h⟩}
  have haC : a.1 ∈ C := ⟨a.2, SimpleGraph.Reachable.refl a⟩
  have hbC : b.1 ∉ C := by
    rintro ⟨_, hr⟩
    exact hnr hr
  have hvC : v ∉ C := by
    rintro ⟨hne', _⟩
    exact hne' rfl
  let S₁ : Set V := insert v C
  let S₂ : Set V := Cᶜ
  have hbS₁ : b.1 ∉ S₁ := by
    rintro (heq | hmem)
    · exact b.2 heq
    · exact hbC hmem
  have haS₂ : a.1 ∉ S₂ := fun h => h haC
  have hsub1 : S₁ ⊆ {u : V | u ≠ b.1} := by
    intro w hw heq
    exact hbS₁ (heq ▸ hw)
  have hsub2 : S₂ ⊆ {u : V | u ≠ a.1} := by
    intro w hw heq
    exact haS₂ (heq ▸ hw)
  have hc1 : (G.induce S₁).Colorable 5 := colorable_induce_of_subset G hsub1 (hcrit b.1)
  have hc2 : (G.induce S₂).Colorable 5 := colorable_induce_of_subset G hsub2 (hcrit a.1)
  obtain ⟨f1⟩ := hc1
  obtain ⟨f2⟩ := hc2
  let c1v : Fin 5 := f1 ⟨v, Or.inl rfl⟩
  let c2v : Fin 5 := f2 ⟨v, hvC⟩
  let σ : Equiv.Perm (Fin 5) := Equiv.swap c2v c1v
  have hσv : σ c2v = c1v := Equiv.swap_apply_left c2v c1v
  apply hnc
  refine ⟨⟨fun w => if h : w ∈ C then f1 ⟨w, Or.inr h⟩ else σ (f2 ⟨w, h⟩), ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simp only [dif_pos hx, dif_pos hy]
    exact f1.valid hxy
  · simp only [dif_pos hx, dif_neg hy]
    by_cases hyv : y = v
    · subst hyv
      have heq : σ (f2 ⟨y, hy⟩) = f1 ⟨y, Or.inl rfl⟩ := hσv
      rw [heq]
      exact f1.valid hxy
    · exfalso
      obtain ⟨hxne, hxr⟩ := hx
      have hadjH : H.Adj ⟨x, hxne⟩ ⟨y, hyv⟩ := hxy
      exact hy ⟨hyv, hxr.trans hadjH.reachable⟩
  · simp only [dif_neg hx, dif_pos hy]
    by_cases hxv : x = v
    · subst hxv
      have heq : σ (f2 ⟨x, hx⟩) = f1 ⟨x, Or.inl rfl⟩ := hσv
      rw [heq]
      exact f1.valid hxy
    · exfalso
      obtain ⟨hyne, hyr⟩ := hy
      have hadjH : H.Adj ⟨y, hyne⟩ ⟨x, hxv⟩ := G.adj_symm hxy
      exact hx ⟨hxv, hyr.trans hadjH.reachable⟩
  · simp only [dif_neg hx, dif_neg hy]
    intro heq
    exact f2.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy (σ.injective heq)

lemma maxDegree_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hne : (Finset.univ : Finset V).Nonempty)
    (h1 : IsDegenerate G₁ 1) (h2 : IsDegenerate G₂ 2)
    (hmin : ∀ v : V, 5 ≤ (G₁ ⊔ G₂).degree v) :
    3 ≤ G₁.maxDegree ∧ 4 ≤ G₂.maxDegree := by
  have hdeg_le : ∀ v : V, (G₁ ⊔ G₂).degree v ≤ G₁.degree v + G₂.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G₁ ⊔ G₂).neighborFinset v ⊆ G₁.neighborFinset v ∪ G₂.neighborFinset v := by
      intro w hw
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.sup_adj] at hw ⊢
      exact hw
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  constructor
  · obtain ⟨v, _, hv⟩ := h2 Finset.univ hne
    have hv2 : G₂.degree v ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hv using 1
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    have h5 := hmin v
    have hle := hdeg_le v
    have hmax := G₁.degree_le_maxDegree v
    omega
  · obtain ⟨v, _, hv⟩ := h1 Finset.univ hne
    have hv1 : G₁.degree v ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hv using 1
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    have h5 := hmin v
    have hle := hdeg_le v
    have hmax := G₂.degree_le_maxDegree v
    omega

lemma card_edgeFinset_congr {V : Type*} (G : SimpleGraph V)
    {i1 i2 : Fintype G.edgeSet} :
    (@SimpleGraph.edgeFinset V G i1).card = (@SimpleGraph.edgeFinset V G i2).card := by
  cases Subsingleton.elim i1 i2
  rfl

lemma isDegenerate_congr_dec {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {d1 d2 : DecidableRel G.Adj} {k : ℕ}
    (h : @IsDegenerate V _ G d1 k) : @IsDegenerate V _ G d2 k := by
  cases Subsingleton.elim d1 d2
  exact h

lemma disjoint_adj {V : Type*} {G₁ G₂ : SimpleGraph V} (h : Disjoint G₁ G₂)
    {u w : V} : ¬ (G₁.Adj u w ∧ G₂.Adj u w) := by
  rintro ⟨h1, h2⟩
  have hle : G₁ ⊓ G₂ ≤ ⊥ := disjoint_iff_inf_le.mp h
  have hbot : (⊥ : SimpleGraph V).Adj u w := hle ⟨h1, h2⟩
  exact hbot

lemma ore_11_wlog {V : Type*} [Fintype V] [DecidableEq V]
    (G₂ : SimpleGraph V) [DecidableRel G₂.Adj]
    (e₂ : V ≃ Fin (Fintype.card V))
    (he₂ : ∀ v : V, (Finset.univ.filter fun w => G₂.Adj v w ∧ e₂ v < e₂ w).card ≤ 2)
    (A B : Finset V) (x y a₁ a₂ : V)
    (hAB_disj : Disjoint A B)
    (hB_card : B.card = 5)
    (ha₁A : a₁ ∈ A) (ha₁max : ∀ u ∈ A, e₂ u ≤ e₂ a₁)
    (ha₂A : a₂ ∈ A.erase a₁) (ha₂max : ∀ u ∈ A.erase a₁, e₂ u ≤ e₂ a₂)
    (hA_tight : ∀ u ∈ (A.erase a₁).erase a₂,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card = 2)
    (hx_rest : x ∈ (A.erase a₁).erase a₂)
    (hyA : y ∈ A) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G₂.Adj x y)
    (hno_both : ∀ b ∈ B, ¬ (G₂.Adj b x ∧ G₂.Adj b y))
    (hS_sum : (∑ u ∈ insert x (insert y B),
      ((insert x (insert y B)).filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 10) :
    False := by
  let S : Finset V := insert x (insert y B)
  have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_rest)
  have hxB : x ∉ B := Finset.disjoint_left.mp hAB_disj hxA
  have hyB : y ∉ B := Finset.disjoint_left.mp hAB_disj hyA
  have hx_not_in : x ∉ insert y B := by simp [hxy_ne, hxB]
  have hd_le_two : ∀ u : V, (S.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card ≤ 2 := by
    intro u
    refine le_trans ?_ (he₂ u)
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  have hd_disj : ∀ u : V,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card +
      (B.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card ≤ 2 := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · refine le_trans ?_ (he₂ u)
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hS_eq_B : ∀ u ∈ ({x, y} : Finset V),
      (S.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w) =
      (B.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w) := by
    intro u hu
    ext w
    simp only [Finset.mem_filter, S, Finset.mem_insert]
    constructor
    · rintro ⟨hw | hw | hw, hadj, hlt⟩
      · subst hw
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd rfl (G₂.ne_of_adj hadj)
        · rw [Finset.mem_singleton.mp hu'] at hadj
          exact absurd (G₂.adj_symm hadj) hxy_nadj
      · subst hw
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd hadj hxy_nadj
        · rw [Finset.mem_singleton.mp hu'] at hadj
          exact absurd rfl (G₂.ne_of_adj hadj)
      · exact ⟨hw, hadj, hlt⟩
    · rintro ⟨hw, hadj, hlt⟩
      exact ⟨Or.inr (Or.inr hw), hadj, hlt⟩
  have hdx_zero : (S.filter fun w => G₂.Adj x w ∧ e₂ x < e₂ w).card = 0 := by
    rw [hS_eq_B x (by simp)]
    have hAx := hA_tight x hx_rest
    have hsum := hd_disj x
    omega
  have hsum_split : (S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card +
      (∑ b ∈ B, (S.filter fun w => G₂.Adj b w ∧ e₂ b < e₂ w).card) = 10 := by
    have h1 := hS_sum
    rw [Finset.sum_insert hx_not_in, Finset.sum_insert hyB] at h1
    change (S.filter fun w => G₂.Adj x w ∧ e₂ x < e₂ w).card +
      ((S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card +
        ∑ b ∈ B, (S.filter fun w => G₂.Adj b w ∧ e₂ b < e₂ w).card) = 10 at h1
    omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b₁, hb₁B, hb₁max⟩ := Finset.exists_max_image B e₂ hBne
  have hB1ne : (B.erase b₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb₁B]
    omega
  obtain ⟨b₂, hb₂B1, hb₂max⟩ := Finset.exists_max_image (B.erase b₁) e₂ hB1ne
  have hdb₁_le_one : (S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsub : (S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w) ⊆ {x, y} := by
      intro w hw
      simp only [Finset.mem_filter, S, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw.1 with rfl | rfl | hwB
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hw.2.2 (not_lt.mpr (hb₁max w hwB))
    have hcard_eq : (S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w).card = 2 := by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    have heq_set : (S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w) = {x, y} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, Finset.card_pair hxy_ne])
    have hx_in : x ∈ S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w := by rw [heq_set]; simp
    have hy_in : y ∈ S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w := by rw [heq_set]; simp
    exact hno_both b₁ hb₁B ⟨(Finset.mem_filter.mp hx_in).2.1, (Finset.mem_filter.mp hy_in).2.1⟩
  have hdy_le : (S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card ≤ 2 := hd_le_two y
  by_cases hdy0 : (S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card = 0
  · rw [← Finset.add_sum_erase _ _ hb₁B] at hsum_split
    have hrest : (∑ b ∈ B.erase b₁, (S.filter fun w => G₂.Adj b w ∧ e₂ b < e₂ w).card) ≤
        ∑ _b ∈ B.erase b₁, 2 := Finset.sum_le_sum fun b _ => hd_le_two b
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb₁B, hB_card] at hrest
    omega
  · have hy_top : y = a₁ ∨ y = a₂ := by
      by_contra hnot
      push Not at hnot
      have hy_rest : y ∈ (A.erase a₁).erase a₂ :=
        Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hyA⟩⟩
      have hAy := hA_tight y hy_rest
      have hsum := hd_disj y
      have hSy : (S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card =
          (B.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card := by
        rw [hS_eq_B y (by simp)]
      omega
    have hxy_lt : e₂ x < e₂ y := by
      have hx_ne_a2 : x ≠ a₂ := (Finset.mem_erase.mp hx_rest).1
      have hx_in_a1 : x ∈ A.erase a₁ := Finset.mem_of_mem_erase hx_rest
      have hx_lt_a2 : e₂ x < e₂ a₂ :=
        lt_of_le_of_ne (ha₂max x hx_in_a1) (fun h => hx_ne_a2 (e₂.injective h))
      have ha2_ne_a1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂A).1
      have ha2_lt_a1 : e₂ a₂ < e₂ a₁ :=
        lt_of_le_of_ne (ha₁max a₂ (Finset.mem_of_mem_erase ha₂A))
          (fun h => ha2_ne_a1 (e₂.injective h))
      rcases hy_top with rfl | rfl
      · exact lt_trans hx_lt_a2 ha2_lt_a1
      · exact hx_lt_a2
    have hBy_pos : 0 < (B.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card := by
      rw [← hS_eq_B y (by simp)]; omega
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hBy_pos
    have hb₀_mem := Finset.mem_filter.mp hb₀
    have hy_lt_b1 : e₂ y < e₂ b₁ := lt_of_lt_of_le hb₀_mem.2.2 (hb₁max b₀ hb₀_mem.1)
    have hx_lt_b1 : e₂ x < e₂ b₁ := lt_trans hxy_lt hy_lt_b1
    have hdb₁_zero : (S.filter fun w => G₂.Adj b₁ w ∧ e₂ b₁ < e₂ w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw ⟨_, hlt⟩
      simp only [S, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwB
      · exact lt_asymm hx_lt_b1 hlt
      · exact lt_asymm hy_lt_b1 hlt
      · exact not_lt.mpr (hb₁max w hwB) hlt
    by_cases hdy1 : (S.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card = 1
    · rw [← Finset.add_sum_erase _ _ hb₁B] at hsum_split
      have hrest : (∑ b ∈ B.erase b₁, (S.filter fun w => G₂.Adj b w ∧ e₂ b < e₂ w).card) ≤
          ∑ _b ∈ B.erase b₁, 2 := Finset.sum_le_sum fun b _ => hd_le_two b
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb₁B, hB_card] at hrest
      omega
    · have hBy_two : (B.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w).card = 2 := by
        rw [← hS_eq_B y (by simp)]; omega
      have hnot_sub : ¬ (B.filter fun w => G₂.Adj y w ∧ e₂ y < e₂ w) ⊆ {b₁} := by
        intro hsub
        have := (Finset.card_le_card hsub).trans (by simp : ({b₁} : Finset V).card ≤ 1)
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨b', hb'_in, hb'_ne⟩ := hnot_sub
      have hb'_ne_b1 : b' ≠ b₁ := by simpa using hb'_ne
      have hb'_mem := Finset.mem_filter.mp hb'_in
      have hb'_in_B1 : b' ∈ B.erase b₁ := Finset.mem_erase.mpr ⟨hb'_ne_b1, hb'_mem.1⟩
      have hy_lt_b2 : e₂ y < e₂ b₂ := lt_of_lt_of_le hb'_mem.2.2 (hb₂max b' hb'_in_B1)
      have hx_lt_b2 : e₂ x < e₂ b₂ := lt_trans hxy_lt hy_lt_b2
      have hdb₂_le_one : (S.filter fun w => G₂.Adj b₂ w ∧ e₂ b₂ < e₂ w).card ≤ 1 := by
        have hsub : (S.filter fun w => G₂.Adj b₂ w ∧ e₂ b₂ < e₂ w) ⊆ {b₁} := by
          intro w hw
          simp only [Finset.mem_filter, S, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw.1 with rfl | rfl | hwB
          · exact absurd hw.2.2 (lt_asymm hx_lt_b2)
          · exact absurd hw.2.2 (lt_asymm hy_lt_b2)
          · by_contra hne
            exact not_lt.mpr (hb₂max w (Finset.mem_erase.mpr ⟨hne, hwB⟩)) hw.2.2
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [← Finset.add_sum_erase _ _ hb₁B, ← Finset.add_sum_erase _ _ hb₂B1] at hsum_split
      have hrest : (∑ b ∈ (B.erase b₁).erase b₂,
          (S.filter fun w => G₂.Adj b w ∧ e₂ b < e₂ w).card) ≤
          ∑ _b ∈ (B.erase b₁).erase b₂, 2 := Finset.sum_le_sum fun b _ => hd_le_two b
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb₂B1,
          Finset.card_erase_of_mem hb₁B, hB_card] at hrest
      omega

lemma ore_11_not_union_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h1 : IsDegenerate G₁ 1) (h2 : IsDegenerate G₂ 2) (hdisj : Disjoint G₁ G₂)
    (hcard : Fintype.card V = 11) (hedges : (G₁ ⊔ G₂).edgeFinset.card = 29)
    (A B : Finset V) (x y : V)
    (hAB_disj : Disjoint A B) (hAB_univ : A ∪ B = Finset.univ)
    (hA_card : A.card = 6) (hB_card : B.card = 5)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy_ne : x ≠ y) (hxy_nadj : ¬ (G₁ ⊔ G₂).Adj x y)
    (hA_deg : ∑ u ∈ A, (A.filter fun w => (G₁ ⊔ G₂).Adj u w).card = 28)
    (hno_cross : ∀ a ∈ A, a ≠ x → a ≠ y → ∀ b ∈ B, ¬ (G₁ ⊔ G₂).Adj a b)
    (hno_both : ∀ b ∈ B, ¬ ((G₁ ⊔ G₂).Adj b x ∧ (G₁ ⊔ G₂).Adj b y)) :
    False := by
  obtain ⟨e₁, he₁⟩ := exists_degeneracy_order G₁ h1
  obtain ⟨e₂, he₂⟩ := exists_degeneracy_order G₂ h2
  have hsum_split : ∀ T : Finset V,
      (∑ u ∈ T, (T.filter fun w => (G₁ ⊔ G₂).Adj u w).card) =
        (∑ u ∈ T, (T.filter fun w => G₁.Adj u w).card) +
        (∑ u ∈ T, (T.filter fun w => G₂.Adj u w).card) := by
    intro T
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_union, SimpleGraph.sup_adj]
      tauto
    · rw [Finset.disjoint_left]
      intro w h1w h2w
      exact disjoint_adj hdisj ⟨(Finset.mem_filter.mp h1w).2, (Finset.mem_filter.mp h2w).2⟩
  -- Total oriented edges in G₂ = 19
  have hG2_univ : (∑ u ∈ (Finset.univ : Finset V),
      (Finset.univ.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 19 := by
    have hdeg := (G₁ ⊔ G₂).sum_degrees_eq_twice_card_edges
    have hdeg_eq : (∑ v : V, (G₁ ⊔ G₂).degree v) =
        ∑ u ∈ (Finset.univ : Finset V), (Finset.univ.filter fun w => (G₁ ⊔ G₂).Adj u w).card := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg_eq, hsum_split Finset.univ,
        sum_filter_adj_eq_twice_oriented G₁ e₁ Finset.univ,
        sum_filter_adj_eq_twice_oriented G₂ e₂ Finset.univ] at hdeg
    have hedges' : (@SimpleGraph.edgeFinset V (G₁ ⊔ G₂) (G₁ ⊔ G₂).fintypeEdgeSet).card = 29 := by
      rw [card_edgeFinset_congr (G₁ ⊔ G₂) (i2 := G₁.fintypeEdgeSetSup G₂)]
      exact hedges
    rw [hedges'] at hdeg
    have hb1 := sum_oriented_le_one G₁ e₁ he₁ Finset.univ (by rw [Finset.card_univ]; omega)
    have hb2 := sum_oriented_le_two G₂ e₂ he₂ Finset.univ (by rw [Finset.card_univ]; omega)
    simp only [Finset.card_univ, hcard] at hb1 hb2
    omega
  -- Oriented edges of G₂ inside A = 9
  have hG2_A : (∑ u ∈ A, (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 9 := by
    rw [hsum_split A,
        sum_filter_adj_eq_twice_oriented G₁ e₁ A,
        sum_filter_adj_eq_twice_oriented G₂ e₂ A] at hA_deg
    have hb1 := sum_oriented_le_one G₁ e₁ he₁ A (by omega)
    have hb2 := sum_oriented_le_two G₂ e₂ he₂ A (by omega)
    omega
  -- Oriented edges of G₂ inside S = insert x (insert y B) equals 10
  let S : Finset V := insert x (insert y B)
  have hxy_nadj2 : ¬ G₂.Adj x y := fun h => hxy_nadj (Or.inr h)
  have hG2_S : (∑ u ∈ S, (S.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 10 := by
    have hpart : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V => G₂.Adj p.1 p.2 ∧ e₂ p.1 < e₂ p.2) =
        ((A ×ˢ A).filter fun p : V × V => G₂.Adj p.1 p.2 ∧ e₂ p.1 < e₂ p.2) ∪
        ((S ×ˢ S).filter fun p : V × V => G₂.Adj p.1 p.2 ∧ e₂ p.1 < e₂ p.2) := by
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · intro ⟨hadj, hlt⟩
        have hu : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (by rw [hAB_univ]; exact Finset.mem_univ u)
        have hw : w ∈ A ∨ w ∈ B := Finset.mem_union.mp (by rw [hAB_univ]; exact Finset.mem_univ w)
        rcases hu with huA | huB <;> rcases hw with hwA | hwB
        · exact Or.inl ⟨⟨huA, hwA⟩, hadj, hlt⟩
        · have hu_xy : u = x ∨ u = y := by
            by_contra hnot; push Not at hnot
            exact hno_cross u huA hnot.1 hnot.2 w hwB (Or.inr hadj)
          refine Or.inr ⟨⟨?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwB)⟩, hadj, hlt⟩
          rcases hu_xy with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hw_xy : w = x ∨ w = y := by
            by_contra hnot; push Not at hnot
            exact hno_cross w hwA hnot.1 hnot.2 u huB (Or.inr (G₂.adj_symm hadj))
          refine Or.inr ⟨⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huB), ?_⟩, hadj, hlt⟩
          rcases hw_xy with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huB),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwB)⟩, hadj, hlt⟩
      · rintro (⟨_, hadj, hlt⟩ | ⟨_, hadj, hlt⟩) <;> exact ⟨hadj, hlt⟩
    have hdisj_prod : Disjoint
        ((A ×ˢ A).filter fun p : V × V => G₂.Adj p.1 p.2 ∧ e₂ p.1 < e₂ p.2)
        ((S ×ˢ S).filter fun p : V × V => G₂.Adj p.1 p.2 ∧ e₂ p.1 < e₂ p.2) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, w⟩ h1p h2p
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_insert] at h1p h2p
      have hu_xy : u = x ∨ u = y := by
        rcases h2p.1.1 with rfl | rfl | huB
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd huB (Finset.disjoint_left.mp hAB_disj h1p.1.1)
      have hw_xy : w = x ∨ w = y := by
        rcases h2p.1.2 with rfl | rfl | hwB
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hwB (Finset.disjoint_left.mp hAB_disj h1p.1.2)
      rcases hu_xy with rfl | rfl <;> rcases hw_xy with rfl | rfl
      · exact G₂.ne_of_adj h1p.2.1 rfl
      · exact hxy_nadj2 h1p.2.1
      · exact hxy_nadj2 (G₂.adj_symm h1p.2.1)
      · exact G₂.ne_of_adj h1p.2.1 rfl
    have hcard_eq := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_prod,
        ← sum_filter_eq_card_product Finset.univ (fun u w => G₂.Adj u w ∧ e₂ u < e₂ w),
        ← sum_filter_eq_card_product A (fun u w => G₂.Adj u w ∧ e₂ u < e₂ w),
        ← sum_filter_eq_card_product S (fun u w => G₂.Adj u w ∧ e₂ u < e₂ w)] at hcard_eq
    omega
  -- Tightness on A: top two vertices a₁, a₂ are adjacent in G₂, all others have out-degree 2 in A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, ha₁A, ha₁max⟩ := Finset.exists_max_image A e₂ hAne
  have hA1ne : (A.erase a₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha₁A]; omega
  obtain ⟨a₂, ha₂A, ha₂max⟩ := Finset.exists_max_image (A.erase a₁) e₂ hA1ne
  have hda1 : (A.filter fun w => G₂.Adj a₁ w ∧ e₂ a₁ < e₂ w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw ⟨_, hlt⟩
    exact not_lt.mpr (ha₁max w hw) hlt
  have hda2_sub : (A.filter fun w => G₂.Adj a₂ w ∧ e₂ a₂ < e₂ w) ⊆ {a₁} := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
    by_contra hne
    exact not_lt.mpr (ha₂max w (Finset.mem_erase.mpr ⟨hne, hw.1⟩)) hw.2.2
  have hda2_le : (A.filter fun w => G₂.Adj a₂ w ∧ e₂ a₂ < e₂ w).card ≤ 1 :=
    (Finset.card_le_card hda2_sub).trans (by simp)
  have hd_A_le : ∀ u ∈ (A.erase a₁).erase a₂,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card ≤ 2 := by
    intro u _
    refine le_trans ?_ (he₂ u)
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  have hA_split := hG2_A
  rw [← Finset.add_sum_erase _ _ ha₁A, ← Finset.add_sum_erase _ _ ha₂A, hda1, zero_add] at hA_split
  have hrest_sum_le : (∑ u ∈ (A.erase a₁).erase a₂,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) ≤ 8 := by
    have hle := Finset.sum_le_sum hd_A_le
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha₂A,
        Finset.card_erase_of_mem ha₁A, hA_card] at hle
    omega
  have hda2_eq : (A.filter fun w => G₂.Adj a₂ w ∧ e₂ a₂ < e₂ w).card = 1 := by omega
  have hrest_sum_eq : (∑ u ∈ (A.erase a₁).erase a₂,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 8 := by omega
  have ha2_adj_a1 : G₂.Adj a₂ a₁ := by
    have hset : (A.filter fun w => G₂.Adj a₂ w ∧ e₂ a₂ < e₂ w) = {a₁} :=
      Finset.eq_of_subset_of_card_le hda2_sub (by rw [hda2_eq]; simp)
    have hmem : a₁ ∈ A.filter fun w => G₂.Adj a₂ w ∧ e₂ a₂ < e₂ w := by rw [hset]; simp
    exact (Finset.mem_filter.mp hmem).2.1
  have hA_tight : ∀ u ∈ (A.erase a₁).erase a₂,
      (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card = 2 := by
    intro u hu
    by_contra hne
    have hlt : (A.filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card ≤ 1 := by
      have := hd_A_le u hu; omega
    have hsum' := hrest_sum_eq
    rw [← Finset.add_sum_erase _ _ hu] at hsum'
    have hle2 : (∑ v ∈ ((A.erase a₁).erase a₂).erase u,
        (A.filter fun w => G₂.Adj v w ∧ e₂ v < e₂ w).card) ≤
        ∑ _v ∈ ((A.erase a₁).erase a₂).erase u, 2 :=
      Finset.sum_le_sum fun v hv => hd_A_le v (Finset.mem_of_mem_erase hv)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu,
        Finset.card_erase_of_mem ha₂A, Finset.card_erase_of_mem ha₁A, hA_card] at hle2
    omega
  have hno_both2 : ∀ b ∈ B, ¬ (G₂.Adj b x ∧ G₂.Adj b y) := fun b hb ⟨hbx, hby⟩ =>
    hno_both b hb ⟨Or.inr hbx, Or.inr hby⟩
  -- At least one of x, y lies in (A.erase a₁).erase a₂
  by_cases hx_rest : x ∈ (A.erase a₁).erase a₂
  · exact ore_11_wlog G₂ e₂ he₂ A B x y a₁ a₂ hAB_disj hB_card ha₁A ha₁max ha₂A ha₂max
      hA_tight hx_rest hyA hxy_ne hxy_nadj2 hno_both2 hG2_S
  · have hy_rest : y ∈ (A.erase a₁).erase a₂ := by
      have hx_top : x = a₁ ∨ x = a₂ := by
        by_contra hnot; push Not at hnot
        exact hx_rest (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hxA⟩⟩)
      by_contra hy_not
      have hy_top : y = a₁ ∨ y = a₂ := by
        by_contra hnot; push Not at hnot
        exact hy_not (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hyA⟩⟩)
      rcases hx_top with rfl | rfl <;> rcases hy_top with rfl | rfl
      · exact hxy_ne rfl
      · exact hxy_nadj2 (G₂.adj_symm ha2_adj_a1)
      · exact hxy_nadj2 ha2_adj_a1
      · exact hxy_ne rfl
    have hS_comm : insert y (insert x B) = insert x (insert y B) := Finset.insert_comm y x B
    have hG2_S' : (∑ u ∈ insert y (insert x B),
        ((insert y (insert x B)).filter fun w => G₂.Adj u w ∧ e₂ u < e₂ w).card) = 10 := by
      rw [hS_comm]; exact hG2_S
    exact ore_11_wlog G₂ e₂ he₂ A B y x a₁ a₂ hAB_disj hB_card ha₁A ha₁max ha₂A ha₂max
      hA_tight hy_rest hxA hxy_ne.symm (fun h => hxy_nadj2 (G₂.adj_symm h))
      (fun b hb ⟨hby, hbx⟩ => hno_both2 b hb ⟨hbx, hby⟩) hG2_S'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_coloring_the_union_of_degenerate_graphs.main := by
  intro hH1 hH2 hH3
  classical
  intro V _ _ G₁ G₂ _ _ h1 h2
  by_contra hnc
  -- Transport the counterexample to Fin n and pass to a minimum-order counterexample
  have hex : ∃ n : ℕ, ∃ (H₁ H₂ : SimpleGraph (Fin n)),
      IsDegenerate H₁ 1 ∧ IsDegenerate H₂ 2 ∧ ¬ (H₁ ⊔ H₂).Colorable 5 := by
    let e := Fintype.equivFin V
    refine ⟨Fintype.card V, G₁.comap e.symm, G₂.comap e.symm,
      isDegenerate_congr_dec _ (isDegenerate_comap_equiv G₁ e.symm h1),
      isDegenerate_congr_dec _ (isDegenerate_comap_equiv G₂ e.symm h2), ?_⟩
    intro hc
    have hcomap : (G₁ ⊔ G₂).comap e.symm = G₁.comap e.symm ⊔ G₂.comap e.symm := rfl
    rw [← hcomap, colorable_comap_equiv] at hc
    exact hnc hc
  let n : ℕ := Nat.find hex
  have hspec := Nat.find_spec hex
  obtain ⟨H₁', H₂, hH1'_deg, hH2_deg, hH_nc⟩ := hspec
  -- Make H₁ and H₂ edge-disjoint without changing H₁ ⊔ H₂ or 1-degeneracy
  obtain ⟨H₁, hH1_eq⟩ : ∃ H₁ : SimpleGraph (Fin n), H₁ = H₁' \ H₂ := ⟨H₁' \ H₂, rfl⟩
  have hH1_le : H₁ ≤ H₁' := hH1_eq ▸ sdiff_le
  have hH1_deg : IsDegenerate H₁ 1 := isDegenerate_of_le hH1_le hH1'_deg
  have hdisj : Disjoint H₁ H₂ := hH1_eq ▸ disjoint_sdiff_self_left
  have hsup_eq : H₁ ⊔ H₂ = H₁' ⊔ H₂ := hH1_eq ▸ sdiff_sup_self H₂ H₁'
  have hnc_min : ¬ (H₁ ⊔ H₂).Colorable 5 := by rwa [hsup_eq]
  -- Every single-vertex deletion is 5-colorable by minimality of n
  have hn_ge_6 : 6 ≤ n := by
    by_contra hlt
    push Not at hlt
    exact hnc_min (colorable_of_card_le (H₁ ⊔ H₂) (by rw [Fintype.card_fin]; omega))
  have hcrit : ∀ v : Fin n, ((H₁ ⊔ H₂).induce {u : Fin n | u ≠ v}).Colorable 5 := by
    intro v
    have hcard_sub : Fintype.card {u : Fin n // u ≠ v} = n - 1 := by
      have h1 : Fintype.card {u : Fin n // u ≠ v} = (Finset.univ.erase v).card := by
        rw [Fintype.card_subtype]; congr 1; ext u; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    let e : Fin (n - 1) ≃ {u : Fin n // u ≠ v} := (Fintype.equivFinOfCardEq hcard_sub).symm
    have hlt_n : n - 1 < n := by omega
    have hmin := Nat.find_min hex hlt_n
    push Not at hmin
    have hc_fin : ((H₁.induce {u : Fin n | u ≠ v}).comap e ⊔
        (H₂.induce {u : Fin n | u ≠ v}).comap e).Colorable 5 :=
      hmin _ _
        (isDegenerate_congr_dec _ (isDegenerate_comap_equiv _ e (isDegenerate_induce H₁ _ hH1_deg)))
        (isDegenerate_congr_dec _ (isDegenerate_comap_equiv _ e (isDegenerate_induce H₂ _ hH2_deg)))
    have hcomap_eq : ((H₁ ⊔ H₂).induce {u : Fin n | u ≠ v}).comap e =
        (H₁.induce {u : Fin n | u ≠ v}).comap e ⊔ (H₂.induce {u : Fin n | u ≠ v}).comap e := rfl
    rw [← hcomap_eq, colorable_comap_equiv] at hc_fin
    exact hc_fin
  -- Derive structural properties of the minimum counterexample
  have hmin_deg : ∀ v : Fin n, 5 ≤ (H₁ ⊔ H₂).degree v :=
    min_degree_ge_five (H₁ ⊔ H₂) hnc_min hcrit
  have hconn : (H₁ ⊔ H₂).Connected := connected_of_critical (H₁ ⊔ H₂) hnc_min hcrit
  have h2conn : ∀ v : Fin n, ((H₁ ⊔ H₂).induce {u : Fin n | u ≠ v}).Connected :=
    two_connected_of_critical (H₁ ⊔ H₂) (by rw [Fintype.card_fin]; omega) hnc_min hcrit
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨hmax1, hmax2⟩ := maxDegree_bounds H₁ H₂ hne_univ hH1_deg hH2_deg hmin_deg
  -- Edge upper bound from degeneracy + degree lower bound gives n ≥ 8
  have hedge_ub : (@SimpleGraph.edgeFinset (Fin n) (H₁ ⊔ H₂) (H₁ ⊔ H₂).fintypeEdgeSet).card ≤ 3 * n - 4 := by
    have h1 := edge_bound_union H₁ H₂ hH1_deg hH2_deg (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h1
    rw [card_edgeFinset_congr (H₁ ⊔ H₂) (i2 := H₁.fintypeEdgeSetSup H₂)]
    exact h1
  have hdeg_sum : 5 * n ≤ 2 * (@SimpleGraph.edgeFinset (Fin n) (H₁ ⊔ H₂) (H₁ ⊔ H₂).fintypeEdgeSet).card := by
    rw [← (H₁ ⊔ H₂).sum_degrees_eq_twice_card_edges]
    have hle := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hmin_deg v
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hn_ge_8 : 8 ≤ n := by omega
  -- Apply H1 (Dirac 1957) to get 5n + 3 ≤ 2 |E|, hence n ≥ 11
  have hdirac : 5 * n + 3 ≤ 2 * (@SimpleGraph.edgeFinset (Fin n) (H₁ ⊔ H₂) (H₁ ⊔ H₂).fintypeEdgeSet).card := by
    have := hH1 (Fin n) (H₁ ⊔ H₂) (by rw [Fintype.card_fin]; omega) hnc_min hcrit
    simpa [Fintype.card_fin] using this
  have hn_ge_11 : 11 ≤ n := by omega
  by_cases hn11 : n = 11
  · -- Case n = 11: |E| = 29, apply H2 (Kostochka-Yancey) and refute Ore-composition
    have hedges29 : (@SimpleGraph.edgeFinset (Fin n) (H₁ ⊔ H₂) (H₁ ⊔ H₂).fintypeEdgeSet).card = 29 := by omega
    obtain ⟨A, B, x, y, hAB_disj, hAB_univ, hA_card, hB_card, hxA, hyA, hxy_ne, hxy_nadj,
      hA_deg, hno_cross, hno_both⟩ :=
      hH2 (Fin n) (H₁ ⊔ H₂) (by rw [Fintype.card_fin]; exact hn11) hedges29 hnc_min hcrit
    have hedges29_sup : (@SimpleGraph.edgeFinset (Fin n) (H₁ ⊔ H₂) (H₁.fintypeEdgeSetSup H₂)).card = 29 := by
      rw [card_edgeFinset_congr (H₁ ⊔ H₂) (i2 := (H₁ ⊔ H₂).fintypeEdgeSet)]
      exact hedges29
    exact ore_11_not_union_degenerate H₁ H₂ hH1_deg hH2_deg hdisj
      (by rw [Fintype.card_fin]; exact hn11) hedges29_sup A B x y
      hAB_disj hAB_univ hA_card hB_card hxA hyA hxy_ne hxy_nadj hA_deg hno_cross hno_both
  · -- Case n ≥ 12: apply H3 (open core)
    have hn_ge_12 : 12 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hdirac_sup : 5 * Fintype.card (Fin n) + 3 ≤ 2 * (H₁ ⊔ H₂).edgeFinset.card := by
      rw [Fintype.card_fin, card_edgeFinset_congr (H₁ ⊔ H₂) (i2 := (H₁ ⊔ H₂).fintypeEdgeSet)]
      exact hdirac
    exact hnc_min (hH3 (Fin n) H₁ H₂ hn_ge_12 hH1_deg hH2_deg hdisj hconn h2conn
      hmin_deg hmax1 hmax2 hdirac_sup hcrit)

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1
