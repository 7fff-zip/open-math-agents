import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1
import Mathlib

/-!
# Step LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H3

A finite graph of maximum degree at most `2k` (`k ≥ 1`) contains a linear forest whose removal
leaves maximum degree at most `2k - 1`. This is the form of Petersen's 2-factor theorem (1891)
used for linear arboricity; the proof here goes through an orientation and Hall's theorem.

1. Orientation (`exists_head`). Hall's theorem for the family that assigns to each edge its two
   endpoints, each in `k` copies, gives every edge a head among its endpoints such that every
   vertex is the head of at most `k` edges: a set `s` of edges meets at least `|s| / k`
   vertices, since each vertex lies on at most `2k` edges and each edge has two endpoints.
2. Matching. A vertex of degree `2k` is the tail of at least `k` arcs. Hall's theorem for the
   family that assigns to each such vertex its out-neighbours gives an injective choice `g` of an
   out-neighbour: `s` such vertices send at least `k |s|` arcs, and every vertex receives at most
   `k`, so they reach at least `|s|` vertices.
3. The arcs `u → g u` form a subgraph `C` of maximum degree at most `2` (one arc out, at most one
   arc in, by injectivity) that touches every vertex of degree `2k`.
4. A greedy spanning forest of `C` (`exists_forest`): add the edges of `C` one by one, keeping an
   edge exactly when its endpoints are not yet connected. Each endpoint of a skipped edge is
   already connected to the other one, so it already has a neighbour. The result `F` is acyclic,
   has maximum degree at most `2`, and touches every vertex that `C` touches, so removing it
   lowers every degree `2k` by at least one.
-/

namespace OMA.LinearForestLowering

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every edge gets a head among its endpoints, and every vertex is the head of at most `k`
edges, when all degrees are at most `2k`. -/
theorem exists_head (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    ∃ hd : G.edgeSet → V, (∀ e : G.edgeSet, hd e ∈ (e : Sym2 V)) ∧
      ∀ v, (univ.filter (fun e : G.edgeSet => hd e = v)).card ≤ k := by
  classical
  let t : G.edgeSet → Finset (V × Fin k) := fun e =>
    (univ.filter (fun v => v ∈ (e : Sym2 V))) ×ˢ univ
  have hall : ∀ s : Finset G.edgeSet, s.card ≤ (s.biUnion t).card := by
    intro s
    set VS : Finset V := univ.filter (fun v => ∃ e : G.edgeSet, e ∈ s ∧ v ∈ (e : Sym2 V))
      with hVS
    have hbu : s.biUnion t = VS ×ˢ (univ : Finset (Fin k)) := by
      ext ⟨v, j⟩
      simp only [t, hVS, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
    rw [hbu, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    -- each edge of `s` has its two endpoints in `VS`
    have htwo : ∀ e : G.edgeSet, e ∈ s → (VS.filter (fun v => v ∈ (e : Sym2 V))).card = 2 := by
      intro e he
      obtain ⟨e, hemem⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := (G.mem_edgeSet.1 hemem).ne
        have : VS.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, hVS, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.mem_iff]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨⟨⟨s(a, b), hemem⟩, he, by simpa [Sym2.mem_iff] using h⟩, h⟩
        rw [this, Finset.card_pair hab]
    -- each vertex lies on at most `2k` edges of `s`
    have hdegs : ∀ v ∈ VS,
        (s.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card ≤ 2 * k := by
      intro v _
      refine le_trans ?_ (hdeg v)
      rw [← G.card_incidenceFinset_eq_degree v]
      have : ((s.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).map
          (Function.Embedding.subtype _)) ⊆ G.incidenceFinset v := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hx
        obtain ⟨e, ⟨-, hv⟩, rfl⟩ := hx
        rw [mem_incidenceFinset]
        exact ⟨e.2, hv⟩
      simpa using Finset.card_le_card this
    have hswap : ∑ e ∈ s, (VS.filter (fun v => v ∈ (e : Sym2 V))).card =
        ∑ v ∈ VS, (s.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : ∑ e ∈ s, (VS.filter (fun v => v ∈ (e : Sym2 V))).card = 2 * s.card := by
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ VS, (s.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card ≤
        VS.card * (2 * k) := by
      calc ∑ v ∈ VS, (s.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card ≤
            ∑ _v ∈ VS, 2 * k := Finset.sum_le_sum hdegs
        _ = VS.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
    have : 2 * s.card ≤ 2 * (VS.card * k) := by
      rw [← h1, hswap]
      calc _ ≤ VS.card * (2 * k) := h2
        _ = 2 * (VS.card * k) := by ring
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun e => (f e).1, fun e => ?_, fun v => ?_⟩
  · have := hft e
    simp only [t, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at this
    exact this
  · have : (univ.filter (fun e : G.edgeSet => (f e).1 = v)).card ≤
        (univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (f e).2) (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hfinj (Prod.ext (ha.trans hb.symm) hab)
    simpa using this

/-- A greedy spanning forest: a subgraph `F ≤ C` without cycles in which every vertex that lies
on an edge of `C` has a neighbour. -/
theorem exists_forest (C : SimpleGraph V) :
    ∃ F ≤ C, F.IsAcyclic ∧ ∀ a b, C.Adj a b → ∃ y, F.Adj a y := by
  classical
  have nbr : ∀ (F : SimpleGraph V) {x y : V}, F.Reachable x y → x ≠ y → ∃ z, F.Adj x z := by
    intro F x y h hxy
    rw [reachable_iff_reflTransGen] at h
    rcases h.cases_head with h | ⟨z, hz, -⟩
    · exact absurd h hxy
    · exact ⟨z, hz⟩
  have key : ∀ s : Finset (V × V), (∀ p ∈ s, C.Adj p.1 p.2) →
      ∃ F ≤ C, F.IsAcyclic ∧ ∀ p ∈ s, (∃ y, F.Adj p.1 y) ∧ (∃ y, F.Adj p.2 y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, bot_le, isAcyclic_bot, by simp⟩
    | insert p s hp ih =>
      intro hs
      obtain ⟨F, hFC, hFa, hcov⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      obtain ⟨a, b⟩ := p
      have hab : C.Adj a b := hs (a, b) (Finset.mem_insert_self _ _)
      by_cases hr : F.Reachable a b
      · refine ⟨F, hFC, hFa, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨nbr F hr hab.ne, nbr F hr.symm hab.ne.symm⟩
        · exact hcov q hq
      · refine ⟨F ⊔ edge a b, sup_le hFC ?_, hFa.sup_edge_of_not_reachable hr, fun q hq => ?_⟩
        · intro x y hxy
          rw [edge_adj] at hxy
          rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          · exact hab
          · exact hab.symm
        · rcases Finset.mem_insert.1 hq with rfl | hq
          · refine ⟨⟨b, Or.inr ?_⟩, ⟨a, Or.inr ?_⟩⟩
            · rw [edge_adj]
              exact ⟨Or.inl ⟨rfl, rfl⟩, hab.ne⟩
            · rw [edge_adj]
              exact ⟨Or.inr ⟨rfl, rfl⟩, hab.ne.symm⟩
          · obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hcov q hq
            exact ⟨⟨y, Or.inl hy⟩, ⟨z, Or.inl hz⟩⟩
  obtain ⟨F, hFC, hFa, hcov⟩ := key (univ.filter (fun p : V × V => C.Adj p.1 p.2))
    (fun p hp => (Finset.mem_filter.1 hp).2)
  exact ⟨F, hFC, hFa, fun a b hab =>
    (hcov (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)).1⟩

end OMA.LinearForestLowering

open Finset SimpleGraph OMA.LinearForestLowering LinearArboricityConjecture in
theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1.H3 := by
  intro k hk V _ G hdeg
  classical
  have hdeg_eq : ∀ v, (G.neighborSet v).ncard = G.degree v := fun v => by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, G.card_neighborFinset_eq_degree]
  have hdeg' : ∀ v, G.degree v ≤ 2 * k := fun v => hdeg_eq v ▸ hdeg v
  obtain ⟨hd, hdmem, hdk⟩ := exists_head G k hdeg'
  -- the arc `u → w`: an edge `uw` with head `w`
  let arc : V → V → Prop := fun u w => ∃ h : G.Adj u w, hd ⟨s(u, w), h⟩ = w
  have arc_or : ∀ {u w : V}, G.Adj u w → arc u w ∨ arc w u := by
    intro u w h
    rcases Sym2.mem_iff.1 (hdmem ⟨s(u, w), h⟩) with h1 | h1
    · right
      refine ⟨h.symm, ?_⟩
      have : (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ := Subtype.ext Sym2.eq_swap
      rw [this]
      exact h1
    · exact Or.inl ⟨h, h1⟩
  -- every vertex receives at most `k` arcs
  have in_le : ∀ w, (univ.filter (fun u => arc u w)).card ≤ k := by
    intro w
    have h1 : (univ.filter (fun u => arc u w)).card ≤
        ((univ.filter (fun e : G.edgeSet => hd e = w)).map
          (Function.Embedding.subtype _)).card := by
      refine Finset.card_le_card_of_injOn (fun u => s(u, w)) ?_ ?_
      · intro u hu
        have hu' : arc u w := by simpa using hu
        obtain ⟨h, hh⟩ := hu'
        exact Finset.mem_map.2 ⟨⟨s(u, w), h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩, rfl⟩
      · intro u _ u' _ huu
        exact Sym2.congr_left.1 huu
    rw [Finset.card_map] at h1
    exact h1.trans (hdk w)
  -- so a vertex of degree `d` is the tail of at least `d - k` arcs
  have out_ge : ∀ u, G.degree u ≤ (univ.filter (fun w => arc u w)).card + k := by
    intro u
    rw [← G.card_neighborFinset_eq_degree]
    calc (G.neighborFinset u).card ≤
          ((univ.filter (fun w => arc u w)) ∪ (univ.filter (fun w => arc w u))).card := by
          apply Finset.card_le_card
          intro w hw
          rw [mem_neighborFinset] at hw
          rcases arc_or hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      _ ≤ (univ.filter (fun w => arc u w)).card + (univ.filter (fun w => arc w u)).card :=
          Finset.card_union_le _ _
      _ ≤ _ := by
          have := in_le u
          omega
  -- Hall: the vertices of degree `2k` get distinct out-neighbours
  set L : Finset V := univ.filter (fun u => G.degree u = 2 * k) with hL
  let t2 : L → Finset V := fun u => univ.filter (fun w => arc u.1 w)
  have hall2 : ∀ s : Finset L, s.card ≤ (s.biUnion t2).card := by
    intro s
    set N := s.biUnion t2 with hN
    have hk1 : ∀ u ∈ s, k ≤ (t2 u).card := by
      intro u _
      have h1 := out_ge u.1
      have h2 : G.degree u.1 = 2 * k := (Finset.mem_filter.1 u.2).2
      have h3 : (t2 u).card = (univ.filter (fun w => arc u.1 w)).card := rfl
      omega
    have hsub : ∀ u ∈ s, t2 u ⊆ N := fun u hu => Finset.subset_biUnion_of_mem t2 hu
    have hcount : ∑ u ∈ s, (t2 u).card = ∑ w ∈ N, (s.filter (fun u => arc u.1 w)).card := by
      have : ∀ u ∈ s, (t2 u).card = (N.filter (fun w => arc u.1 w)).card := by
        intro u hu
        congr 1
        ext w
        simp only [t2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          exact ⟨hsub u hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), h⟩
        · exact fun h => h.2
      rw [Finset.sum_congr rfl this]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hin : ∀ w ∈ N, (s.filter (fun u => arc u.1 w)).card ≤ k := by
      intro w _
      refine le_trans ?_ (in_le w)
      have : (s.filter (fun u => arc u.1 w)).map (Function.Embedding.subtype _) ⊆
          univ.filter (fun u => arc u w) := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hx
        obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
      simpa using Finset.card_le_card this
    have hA : k * s.card ≤ ∑ u ∈ s, (t2 u).card := by
      calc k * s.card = ∑ _u ∈ s, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hk1
    have hB : ∑ w ∈ N, (s.filter (fun u => arc u.1 w)).card ≤ k * N.card := by
      calc _ ≤ ∑ _w ∈ N, k := Finset.sum_le_sum hin
        _ = k * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcount] at hA
    exact Nat.le_of_mul_le_mul_left (hA.trans hB) hk
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t2).1 hall2
  have hg : ∀ u : L, arc u.1 (g u) := fun u => (Finset.mem_filter.1 (hgt u)).2
  -- the arcs `u → g u` form `C`
  let C : SimpleGraph V := SimpleGraph.fromRel (fun a b => ∃ h : a ∈ L, g ⟨a, h⟩ = b)
  have hCG : C ≤ G := by
    intro a b hab
    rcases hab with ⟨-, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact (hg ⟨a, h⟩).1
    · exact (hg ⟨b, h⟩).1.symm
  have hC2 : ∀ x, (C.neighborSet x).ncard ≤ 2 := by
    intro x
    obtain ⟨a, ha⟩ : ∃ a, ∀ y, (∃ h : x ∈ L, g ⟨x, h⟩ = y) → y = a := by
      by_cases hx : x ∈ L
      · exact ⟨g ⟨x, hx⟩, fun y ⟨_, hy⟩ => hy.symm⟩
      · exact ⟨x, fun y ⟨h, _⟩ => absurd h hx⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ y, (∃ h : y ∈ L, g ⟨y, h⟩ = x) → y = b := by
      by_cases hex : ∃ y, ∃ h : y ∈ L, g ⟨y, h⟩ = x
      · obtain ⟨y0, h0, hy0⟩ := hex
        refine ⟨y0, fun y ⟨h, hy⟩ => ?_⟩
        exact congrArg Subtype.val (hginj (hy.trans hy0.symm))
      · exact ⟨x, fun y hy => absurd ⟨y, hy⟩ hex⟩
    have hsub : C.neighborSet x ⊆ {a, b} := by
      intro y hy
      have hy' : C.Adj x y := hy
      rcases hy' with ⟨-, hxy | hyx⟩
      · exact Or.inl (ha y hxy)
      · exact Or.inr (hb y hyx)
    calc (C.neighborSet x).ncard ≤ ({a, b} : Set V).ncard := Set.ncard_le_ncard hsub
      _ ≤ ({b} : Set V).ncard + 1 := Set.ncard_insert_le a {b}
      _ = 2 := by rw [Set.ncard_singleton]
  -- a greedy spanning forest of `C`
  obtain ⟨F, hFC, hFa, hFcov⟩ := exists_forest C
  refine ⟨F, hFC.trans hCG, ⟨hFa, fun v => ?_⟩, fun v => ?_⟩
  · exact (Set.ncard_le_ncard (fun y hy => hFC hy)).trans (hC2 v)
  · by_cases hv : G.degree v = 2 * k
    · have hvL : v ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      have hCv : C.Adj v (g ⟨v, hvL⟩) := ⟨(hg ⟨v, hvL⟩).1.ne, Or.inl ⟨hvL, rfl⟩⟩
      obtain ⟨y, hy⟩ := hFcov _ _ hCv
      have hyG : y ∈ G.neighborSet v := hCG (hFC hy)
      have hsub : (G \ F).neighborSet v ⊆ G.neighborSet v \ {y} := by
        intro w hw
        have hw' : (G \ F).Adj v w := hw
        rw [sdiff_adj] at hw'
        refine ⟨hw'.1, ?_⟩
        rintro rfl
        exact hw'.2 hy
      calc ((G \ F).neighborSet v).ncard ≤ (G.neighborSet v \ {y}).ncard :=
            Set.ncard_le_ncard hsub
        _ = (G.neighborSet v).ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyG
        _ ≤ 2 * k - 1 := by
            have := hdeg v
            omega
    · have hlt : (G.neighborSet v).ncard ≤ 2 * k - 1 := by
        have h1 := hdeg_eq v
        have h2 := hdeg' v
        omega
      refine (Set.ncard_le_ncard (fun w hw => ?_)).trans hlt
      have hw' : (G \ F).Adj v w := hw
      rw [sdiff_adj] at hw'
      exact hw'.1
