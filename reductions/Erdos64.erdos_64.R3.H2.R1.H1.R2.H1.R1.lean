import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Edge-minimality, C4-freeness, and bridge-doubling reduction for 1-almost-bipartite graphs

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1` (every finite graph `G` with `δ(G) ≥ 3`,
an apex `r` with `deg(r) ≥ 4`, and `G - r` bipartite contains a cycle of length `2^k` for some
`k ≥ 2`) into two sharper, structurally constrained sub-problems:

1. `H1` (bipartite `C4`-free edge-minimal graphs): every nonempty finite bipartite `C4`-free graph
   with minimum degree at least `3` in which every edge has a degree-`3` endpoint contains a
   dyadic cycle of length `2^k` (`k ≥ 2`).
2. `H2` (balanced 1-almost-bipartite `C4`-free edge-minimal graphs): every finite `C4`-free graph
   with `δ(G) ≥ 3`, `deg(r) ≥ 4`, independent high-degree vertices off `r`, apex minimality
   (`deg(r) = 4` or all neighbors of `r` have degree `3`), and a proper 2-coloring of `G - r`
   in which `r` has at least two neighbors of each color, contains a dyadic cycle (`k ≥ 2`).

Unconditionally proved below:
- `four_cycle_of_common_neighbors`: two distinct vertices with two distinct common neighbors
  immediately yield a `2^2`-cycle.
- `delete_edge_degree_ge` and `bipartite_edge_minimal`: edge-deletion minimality reduces both
  bipartite and 1-almost-bipartite graphs to instances with independent high-degree vertices.
- `bridge_double_bipartite`: given any bipartite graph `G'` with a single vertex `a` of degree
  `2` and all other vertices of degree at least `3`, joining two disjoint copies of `G'` by a
  single bridge edge between the two copies of `a` yields a bipartite graph on `V ⊕ V` with
  minimum degree at least `3` whose every cycle avoids the bridge and projects to a cycle of the
  exact same length in `G'`.
- Elimination of monochromatic and singleton color-class neighborhoods of `r`: if `r` has at most
  one neighbor of either color in `G - r`, deleting that unique odd-parity edge (if present)
  leaves a bipartite graph with at most one vertex of degree `2`, which reduces directly (or via
  `bridge_double_bipartite`) to `H1`.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1

open SimpleGraph
open scoped Classical

/-- Bipartite `C4`-free edge-minimal Erdős-Gyárfás: every nonempty finite bipartite `C4`-free
graph of minimum degree at least `3` in which every edge touches a degree-`3` vertex contains a
cycle of length `2^k` for some `k ≥ 2`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ u v, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Balanced 1-almost-bipartite `C4`-free edge-minimal Erdős-Gyárfás: every finite `C4`-free
graph of minimum degree at least `3` with apex `r` of degree at least `4`, edge-minimal with
respect to these degree bounds, and a proper 2-coloring of `G - r` in which `r` has at least
two neighbors of each color, contains a cycle of length `2^k` for some `k ≥ 2`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

section ReductionLemmas

/-- Two distinct vertices sharing two distinct common neighbors immediately form a `2^2`-cycle. -/
theorem four_cycle_of_common_neighbors {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hcb : G.Adj c b) (had : G.Adj a d) (hcd : G.Adj c d) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2^k := by
  let w : G.Walk a a := .cons hab (.cons hcb.symm (.cons hcd (.cons had.symm .nil)))
  refine ⟨2, a, w, by decide, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, (by decide : 3 ≤ 4)⟩
  simp [w, Walk.cons_isPath_iff, hab.ne.symm, hcb.ne.symm, had.ne.symm, hcd.ne, hac.symm, hbd]

/-- Deleting one edge drops the degree of its two endpoints by at most `1` and leaves all other
degrees unchanged. -/
lemma delete_edge_degree_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b x : V) :
    G.degree x ≤ (G.deleteEdges {s(a, b)}).degree x + (if x = a ∨ x = b then 1 else 0) := by
  classical
  let H := G.deleteEdges {s(a, b)}
  change G.degree x ≤ H.degree x + _
  let rem : Finset V := if x = a then {b} else if x = b then {a} else ∅
  have hsub : G.neighborFinset x ⊆ H.neighborFinset x ∪ rem := by
    intro y hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    apply Finset.mem_union.mpr
    by_cases he : s(x, y) = s(a, b)
    · right
      rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (a, b))).mp he with h1 | h2
      · have hx : x = a := congrArg Prod.fst h1
        have hyb : y = b := congrArg Prod.snd h1
        simp [rem, hx, hyb]
      · have hx : x = b := congrArg Prod.fst h2
        have hya : y = a := congrArg Prod.snd h2
        by_cases hab : a = b <;> simp [rem, hx, hya, hab, eq_comm]
    · left
      exact (H.mem_neighborFinset x y).mpr (deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩)
  have hcard : G.degree x ≤ H.degree x + rem.card := by
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrem : rem.card ≤ (if x = a ∨ x = b then 1 else 0) := by
    dsimp [rem]
    by_cases hxa : x = a
    · rw [if_pos hxa, if_pos (Or.inl hxa)]
      simp
    · by_cases hxb : x = b
      · rw [if_neg hxa, if_pos hxb, if_pos (Or.inr hxb)]
        simp
      · rw [if_neg hxa, if_neg hxb, if_neg (by push Not; exact ⟨hxa, hxb⟩)]
        simp
  omega

/-- Deleting an existing edge strictly decreases `G.edgeFinset.card`. -/
lemma delete_edge_card_lt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).edgeFinset.card < G.edgeFinset.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono (G.deleteEdges_le _) he
  · intro heq
    have hmem : s(a, b) ∈ (G.deleteEdges {s(a, b)}).edgeFinset := by
      rw [heq, mem_edgeFinset]
      exact hab
    rw [mem_edgeFinset] at hmem
    have hnot : ¬ (G.deleteEdges {s(a, b)}).Adj a b := by
      simp [deleteEdges_adj]
    exact hnot hmem

/-- Any bipartite graph with minimum degree at least `3` reduces to `H1` by deleting edges
between vertices of degree at least `4`. -/
theorem bipartite_of_H1 (h1 : H1) (m : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      (∀ v, 3 ≤ G.degree v) →
      (∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V G _ _ _ hm hdeg hbip
    classical
    by_cases hred : ∃ a b : V, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b
    · obtain ⟨a, b, hab, ha, hb⟩ := hred
      let G' := G.deleteEdges {s(a, b)}
      have hle : G' ≤ G := G.deleteEdges_le _
      have hlt : G'.edgeFinset.card < m := hm ▸ delete_edge_card_lt G hab
      have hdeg' : ∀ v, 3 ≤ G'.degree v := by
        intro v
        have hbd : G.degree v ≤ G'.degree v + (if v = a ∨ v = b then 1 else 0) :=
          delete_edge_degree_bound G a b v
        by_cases hv : v = a ∨ v = b
        · rcases hv with rfl | rfl <;> (simp only [true_or, or_true, ↓reduceIte] at hbd; omega)
        · simp only [hv, ↓reduceIte] at hbd
          have := hdeg v
          omega
      have hbip' : ∃ color : V → Bool, ∀ u v, G'.Adj u v → color u ≠ color v := by
        obtain ⟨col, hcol⟩ := hbip
        exact ⟨col, fun u v huv => hcol u v (hle huv)⟩
      obtain ⟨k, v, c, hk, hc, hl⟩ := ih G'.edgeFinset.card hlt V G' rfl hdeg' hbip'
      exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by simpa only [Walk.length_mapLe] using hl⟩
    · push Not at hred
      have hmin : ∀ u v, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3 := by
        intro u v huv
        have hu := hdeg u
        have hv := hdeg v
        by_contra hboth
        push Not at hboth
        have := hred u v huv (by omega)
        omega
      by_cases hc4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
          G.Adj a b ∧ G.Adj c b ∧ G.Adj a d ∧ G.Adj c d
      · obtain ⟨a, b, c, d, hac, hbd, hab, hcb, had, hcd⟩ := hc4
        exact four_cycle_of_common_neighbors hac hbd hab hcb had hcd
      · push Not at hc4
        exact h1 V G hdeg hmin hc4 hbip

/-- Bridge-doubling reduction: given any finite bipartite graph `G'` with a single vertex `a` of
degree `2` and all other vertices of degree at least `3`, gluing two disjoint copies of `G'` by
a single bridge edge between the two copies of `a` yields a bipartite graph on `V ⊕ V` of minimum
degree at least `3` whose every cycle avoids the bridge and lifts back to `G'` at identical length. -/
theorem bridge_double_bipartite (h1 : H1) {V : Type} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : 2 ≤ G'.degree a)
    (others : ∀ v, v ≠ a → 3 ≤ G'.degree v)
    (col : V → Bool) (proper : ∀ u v, G'.Adj u v → col u ≠ col v) :
    ∃ (k : ℕ) (v : V) (c : G'.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }
  have : Nonempty (V ⊕ V) := ⟨Sum.inl a⟩
  have hbipH : ∃ cH : (V ⊕ V) → Bool, ∀ x y, H.Adj x y → cH x ≠ cH y := by
    refine ⟨fun x => match x with | Sum.inl u => col u | Sum.inr u => !(col u), ?_⟩
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v => exact proper u v hxy
      | inr v =>
        obtain ⟨hu, hv⟩ := hxy
        rw [hu, hv]
        cases hca : col a <;> simp
    | inr u =>
      cases y with
      | inl v =>
        obtain ⟨hu, hv⟩ := hxy
        rw [hu, hv]
        cases hca : col a <;> simp
      | inr v =>
        have h := proper u v hxy
        cases h1' : col u <;> cases h2' : col v <;> simp_all
  have hdegH : ∀ x : V ⊕ V, 3 ≤ H.degree x := by
    intro x
    cases x with
    | inl u =>
      let f : V ↪ V ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩
      by_cases hua : u = a
      · subst u
        have hsub : insert (Sum.inr a) ((G'.neighborFinset a).map f) ⊆ H.neighborFinset (Sum.inl a) := by
          intro y hy
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact ⟨rfl, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy'
            exact (G'.mem_neighborFinset a w).mp hw
        have hfresh : Sum.inr a ∉ (G'.neighborFinset a).map f := by
          intro hm
          obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
          exact Sum.inl_ne_inr hw
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hfresh, Finset.card_map,
          card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        omega
      · have hsub : (G'.neighborFinset u).map f ⊆ H.neighborFinset (Sum.inl u) := by
          intro y hy
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
          exact (H.mem_neighborFinset ..).mpr ((G'.mem_neighborFinset u w).mp hw)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        exact (others u hua).trans hcard
    | inr u =>
      let f : V ↪ V ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩
      by_cases hua : u = a
      · subst u
        have hsub : insert (Sum.inl a) ((G'.neighborFinset a).map f) ⊆ H.neighborFinset (Sum.inr a) := by
          intro y hy
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact ⟨rfl, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy'
            exact (G'.mem_neighborFinset a w).mp hw
        have hfresh : Sum.inl a ∉ (G'.neighborFinset a).map f := by
          intro hm
          obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
          exact Sum.inr_ne_inl hw
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hfresh, Finset.card_map,
          card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        omega
      · have hsub : (G'.neighborFinset u).map f ⊆ H.neighborFinset (Sum.inr u) := by
          intro y hy
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
          exact (H.mem_neighborFinset ..).mpr ((G'.mem_neighborFinset u w).mp hw)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        exact (others u hua).trans hcard
  obtain ⟨k, x, c, hk, hc, hlen⟩ := bipartite_of_H1 h1 H.edgeFinset.card (V ⊕ V) H rfl hdegH hbipH
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)
  have hno_bridge : s(Sum.inl a, Sum.inr a) ∉ c.edges := by
    intro hbr
    obtain ⟨hstep, p, hp, _⟩ :=
      (OMA.R_Erdos64_erdos_64_R3_H2_R1.through_iff_first H (Sum.inr a) (Sum.inl a) c.length).mp
        ⟨x, c, hc, rfl, hbr⟩
    have haway : s(Sum.inl a, Sum.inr a) ∉ p.edges := ((Walk.cons_isCycle_iff p hstep).mp hp).2
    have hcontra := hside p haway
    simp at hcontra
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨k, u, d, hk, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨k, u, d, hk, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩

/-- Strong-induction edge-minimality step for `OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1`. -/
theorem main_by_edges (h1 : H1) (h2 : H2) (m : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
      G.edgeFinset.card = m →
      (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
      (∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V G _ _ r hm hdeg hdegr hcol
    classical
    by_cases hred1 : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b
    · obtain ⟨a, b, har, hbr, hab, ha, hb⟩ := hred1
      let G' := G.deleteEdges {s(a, b)}
      have hle : G' ≤ G := G.deleteEdges_le _
      have hlt : G'.edgeFinset.card < m := hm ▸ delete_edge_card_lt G hab
      have hdeg' : ∀ v, 3 ≤ G'.degree v := by
        intro v
        have hbd : G.degree v ≤ G'.degree v + (if v = a ∨ v = b then 1 else 0) :=
          delete_edge_degree_bound G a b v
        by_cases hv : v = a ∨ v = b
        · rcases hv with rfl | rfl <;> (simp only [true_or, or_true, ↓reduceIte] at hbd; omega)
        · simp only [hv, ↓reduceIte] at hbd
          have := hdeg v
          omega
      have hdegr' : 4 ≤ G'.degree r := by
        have hbd : G.degree r ≤ G'.degree r + (if r = a ∨ r = b then 1 else 0) :=
          delete_edge_degree_bound G a b r
        have hnr : ¬ (r = a ∨ r = b) := by
          push Not
          exact ⟨har.symm, hbr.symm⟩
        simp only [hnr, ↓reduceIte] at hbd
        omega
      have hcol' : ∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G'.Adj u v → color u ≠ color v := by
        obtain ⟨col, hproper⟩ := hcol
        exact ⟨col, fun u v hu hv huv => hproper u v hu hv (hle huv)⟩
      obtain ⟨k, v, c, hk, hc, hl⟩ := ih G'.edgeFinset.card hlt V G' r rfl hdeg' hdegr' hcol'
      exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by simpa only [Walk.length_mapLe] using hl⟩
    by_cases hred2 : 4 < G.degree r ∧ ∃ u : V, G.Adj r u ∧ 3 < G.degree u
    · obtain ⟨hr5, u, hru, hu4⟩ := hred2
      let G' := G.deleteEdges {s(r, u)}
      have hle : G' ≤ G := G.deleteEdges_le _
      have hlt : G'.edgeFinset.card < m := hm ▸ delete_edge_card_lt G hru
      have hdeg' : ∀ v, 3 ≤ G'.degree v := by
        intro v
        have hbd : G.degree v ≤ G'.degree v + (if v = r ∨ v = u then 1 else 0) :=
          delete_edge_degree_bound G r u v
        by_cases hv : v = r ∨ v = u
        · rcases hv with rfl | rfl <;> (simp only [true_or, or_true, ↓reduceIte] at hbd; omega)
        · simp only [hv, ↓reduceIte] at hbd
          have := hdeg v
          omega
      have hdegr' : 4 ≤ G'.degree r := by
        have hbd : G.degree r ≤ G'.degree r + (if r = r ∨ r = u then 1 else 0) :=
          delete_edge_degree_bound G r u r
        simp only [true_or, ↓reduceIte] at hbd
        omega
      have hcol' : ∃ color : V → Bool, ∀ u v, u ≠ r → v ≠ r → G'.Adj u v → color u ≠ color v := by
        obtain ⟨col, hproper⟩ := hcol
        exact ⟨col, fun x y hx hy hxy => hproper x y hx hy (hle hxy)⟩
      obtain ⟨k, v, c, hk, hc, hl⟩ := ih G'.edgeFinset.card hlt V G' r rfl hdeg' hdegr' hcol'
      exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by simpa only [Walk.length_mapLe] using hl⟩
    by_cases hc4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj c b ∧ G.Adj a d ∧ G.Adj c d
    · obtain ⟨a, b, c, d, hac, hbd, hab, hcb, had, hcd⟩ := hc4
      exact four_cycle_of_common_neighbors hac hbd hab hcb had hcd
    push Not at hred1 hred2 hc4
    have hmin_off : ∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3 := by
      intro u v hu hv huv
      have hdu := hdeg u
      have hdv := hdeg v
      by_contra hboth
      push Not at hboth
      have := hred1 u v hu hv huv (by omega)
      omega
    have hmin_r : G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3 := by
      by_cases hr4 : G.degree r = 4
      · exact Or.inl hr4
      · right
        intro u hru
        have hdu := hdeg u
        have := hred2 (by omega) u hru
        omega
    obtain ⟨color, hproper⟩ := hcol
    let N0 : Finset V := Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)
    let N1 : Finset V := Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)
    have hsolve_le_one : ∀ (b : Bool),
        (Finset.univ.filter (fun u => G.Adj r u ∧ color u = b)).card ≤ 1 →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
      intro b hle1
      let Nb : Finset V := Finset.univ.filter (fun u => G.Adj r u ∧ color u = b)
      have : Nonempty V := ⟨r⟩
      by_cases h0 : Nb.card = 0
      · have hnone : ∀ u, G.Adj r u → color u ≠ b := by
          intro u hru hcb
          have hmem : u ∈ Nb := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru, hcb⟩
          have hpos : 0 < Nb.card := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
        have hbipG : ∃ col' : V → Bool, ∀ u v, G.Adj u v → col' u ≠ col' v := by
          refine ⟨fun v => if v = r then b else color v, ?_⟩
          intro u v huv
          by_cases hur : u = r
          · subst u
            have hvr : v ≠ r := huv.ne.symm
            simpa [hvr] using (hnone v huv).symm
          · by_cases hvr : v = r
            · subst v
              simpa [hur] using hnone u huv.symm
            · simpa [hur, hvr] using hproper u v hur hvr huv
        exact bipartite_of_H1 h1 G.edgeFinset.card V G rfl hdeg hbipG
      · have hcard1 : Nb.card = 1 := by
          have hle1' : Nb.card ≤ 1 := hle1
          omega
        obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard1
        have ha_mem : a ∈ Nb := haEq.symm ▸ Finset.mem_singleton_self a
        have hra : G.Adj r a := (Finset.mem_filter.mp ha_mem).2.1
        have hca : color a = b := (Finset.mem_filter.mp ha_mem).2.2
        have honly : ∀ u, G.Adj r u → color u = b → u = a := by
          intro u hru hcu
          have hu_mem : u ∈ Nb := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru, hcu⟩
          rw [haEq, Finset.mem_singleton] at hu_mem
          exact hu_mem
        let G' := G.deleteEdges {s(r, a)}
        have hleG : G' ≤ G := G.deleteEdges_le _
        let col' : V → Bool := fun v => if v = r then b else color v
        have hproper' : ∀ u v, G'.Adj u v → col' u ≠ col' v := by
          intro u v huv
          obtain ⟨huvG, hne⟩ := deleteEdges_adj.mp huv
          by_cases hur : u = r
          · subst u
            have hvr : v ≠ r := huvG.ne.symm
            have hva : v ≠ a := fun h => hne (by simp [h])
            have hvcol : color v ≠ b := fun h => hva (honly v huvG h)
            simpa [col', hvr] using hvcol.symm
          · by_cases hvr : v = r
            · subst v
              have hua : u ≠ a := fun h => hne (by simp [h, Sym2.eq_swap])
              have hucol : color u ≠ b := fun h => hua (honly u huvG.symm h)
              simpa [col', hur] using hucol
            · simpa [col', hur, hvr] using hproper u v hur hvr huvG
        have hdeg_other : ∀ v, v ≠ a → 3 ≤ G'.degree v := by
          intro v hva
          have hbd : G.degree v ≤ G'.degree v + (if v = r ∨ v = a then 1 else 0) :=
            delete_edge_degree_bound G r a v
          by_cases hvr : v = r
          · subst v
            simp only [true_or, ↓reduceIte] at hbd
            omega
          · have hnv : ¬ (v = r ∨ v = a) := by push Not; exact ⟨hvr, hva⟩
            simp only [hnv, ↓reduceIte] at hbd
            have := hdeg v
            omega
        have hdega : 2 ≤ G'.degree a := by
          have hbd : G.degree a ≤ G'.degree a + (if a = r ∨ a = a then 1 else 0) :=
            delete_edge_degree_bound G r a a
          simp only [or_true, ↓reduceIte] at hbd
          have := hdeg a
          omega
        obtain ⟨k, v, c, hk, hc, hl⟩ :=
          bridge_double_bipartite h1 G' a hdega hdeg_other col' hproper'
        exact ⟨k, v, c.mapLe hleG, hk, hc.mapLe hleG, by simpa only [Walk.length_mapLe] using hl⟩
    by_cases hN0 : N0.card ≤ 1
    · exact hsolve_le_one false hN0
    by_cases hN1 : N1.card ≤ 1
    · exact hsolve_le_one true hN1
    have hN0_ge : 2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card := by
      dsimp only [N0] at hN0
      omega
    have hN1_ge : 2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card := by
      dsimp only [N1] at hN1
      omega
    exact h2 V G r hdeg hdegr hmin_off hmin_r hc4 ⟨color, hproper, hN0_ge, hN1_ge⟩

end ReductionLemmas

/-- Main reduction: bipartite `C4`-free edge-minimal graphs (`H1`) and balanced 1-almost-bipartite
`C4`-free edge-minimal graphs (`H2`) imply `OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 V G _ _ r hdeg hdegr hcol
  exact main_by_edges h1 h2 G.edgeFinset.card V G r rfl hdeg hdegr hcol

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1
