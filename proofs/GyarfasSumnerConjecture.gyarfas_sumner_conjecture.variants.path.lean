import FormalConjectures.Wikipedia.GyarfasSumnerConjecture

/-!
# Proof of Gyárfás's Theorem (1987) for Paths

Induced-path peeling proof that for every `n`, the class of `P_n`-free finite graphs is χ-bounded.
-/

open SimpleGraph

namespace GyarfasPathProof

open GyarfasSumnerConjecture

/-- Explicit χ-bounding function for `P_n`-free graphs (`n ≥ 2`):
`f(0) = 0` and `f(ω + 1) = 1 + (n - 2) * f(ω)`. -/
private def gyarfasBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => 1 + (n - 2) * gyarfasBound n ω

/-- An induced subgraph of a `T`-free graph is `T`-free. -/
private lemma not_isIndContained_induce {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
    (S : Set V) (hfree : ¬ SimpleGraph.IsIndContained T G) :
    ¬ SimpleGraph.IsIndContained T (G.induce S) := by
  intro ⟨e⟩
  exact hfree ⟨⟨⟨fun w => (e w).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun {_ _} => e.map_rel_iff⟩⟩

/-- In a `K_{ω+2}`-free graph, the subgraph induced by any subset of a vertex's neighborhood
is `K_{ω+1}`-free. -/
private lemma cliqueFree_induce_of_subset_neighbor {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {ω : ℕ} (hcf : G.CliqueFree (ω + 2))
    (v : V) (S : Set V) (hS : ∀ u ∈ S, G.Adj v u) :
    (G.induce S).CliqueFree (ω + 1) := by
  intro t ht
  let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ t' := by
    intro hv
    rcases Finset.mem_map.mp hv with ⟨⟨u, huS⟩, _, huv⟩
    dsimp at huv
    subst huv
    exact G.loopless.irrefl u (hS u huS)
  have hcard : (insert v t').card = ω + 2 := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht.card_eq]
  have hclique : G.IsClique ((insert v t' : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, t',
      Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
    rcases ha with rfl | ⟨⟨a', ha'S⟩, ha't, rfl⟩
    · rcases hb with rfl | ⟨⟨b', hb'S⟩, _, rfl⟩
      · exact (hab rfl).elim
      · exact hS b' hb'S
    · rcases hb with rfl | ⟨⟨b', hb'S⟩, hb't, rfl⟩
      · exact (hS a' ha'S).symm
      · have hne : (⟨a', ha'S⟩ : S) ≠ ⟨b', hb'S⟩ := fun h => hab (congrArg Subtype.val h)
        exact ht.isClique ha't hb't hne
  exact hcf (insert v t') ⟨hclique, hcard⟩

/-- Combine a `k₁`-coloring of `S₁` and a `k₂`-coloring of `C \ S₁` into a `(k₁ + k₂)`-coloring
of `C`. -/
private lemma colorable_induce_union_sdiff {V : Type} {G : SimpleGraph V}
    (C S₁ : Set V) {k₁ k₂ : ℕ}
    (h₁ : (G.induce S₁).Colorable k₁)
    (h₂ : (G.induce (C \ S₁)).Colorable k₂) :
    (G.induce C).Colorable (k₁ + k₂) := by
  classical
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  have hdiff : ∀ {a : V}, a ∈ C → a ∉ S₁ → a ∈ C \ S₁ := fun h1 h2 => ⟨h1, h2⟩
  refine ⟨⟨fun x =>
    if hx : x.val ∈ S₁ then
      Fin.castAdd k₂ (c₁ ⟨x.val, hx⟩)
    else
      Fin.natAdd k₁ (c₂ ⟨x.val, hdiff x.prop hx⟩), ?_⟩⟩
  intro x y hxy
  by_cases hx : x.val ∈ S₁ <;> by_cases hy : y.val ∈ S₁
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd] at hval
    exact c₁.valid (v := ⟨x.val, hx⟩) (w := ⟨y.val, hy⟩) hxy (Fin.ext hval)
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (c₁ ⟨x.val, hx⟩).isLt
    omega
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (c₁ ⟨y.val, hy⟩).isLt
    omega
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_natAdd] at hval
    exact c₂.valid (v := ⟨x.val, hdiff x.prop hx⟩)
      (w := ⟨y.val, hdiff y.prop hy⟩) hxy (Fin.ext (by omega))

/-- Vertex subset of `V` corresponding to a connected component of `G.induce R`. -/
private def componentSet {V : Type} (G : SimpleGraph V) (R : Set V)
    (comp : (G.induce R).ConnectedComponent) : Set V :=
  {v : V | ∃ hv : v ∈ R, (G.induce R).connectedComponentMk ⟨v, hv⟩ = comp}

private lemma componentSet_subset {V : Type} (G : SimpleGraph V) (R : Set V)
    (comp : (G.induce R).ConnectedComponent) :
    componentSet G R comp ⊆ R :=
  fun _ ⟨hv, _⟩ => hv

private lemma componentSet_nonempty {V : Type} (G : SimpleGraph V) (R : Set V)
    (comp : (G.induce R).ConnectedComponent) :
    (componentSet G R comp).Nonempty := by
  obtain ⟨⟨v, hv⟩, hcomp⟩ := comp.nonempty_supp
  exact ⟨v, hv, hcomp⟩

private lemma preconnected_componentSet {V : Type} (G : SimpleGraph V) (R : Set V)
    (comp : (G.induce R).ConnectedComponent) :
    (G.induce (componentSet G R comp)).Preconnected := by
  intro ⟨u, huR, hu⟩ ⟨v, hvR, hv⟩
  have hreach : (G.induce R).Reachable ⟨u, huR⟩ ⟨v, hvR⟩ :=
    SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
  obtain ⟨w⟩ := hreach
  have lift : ∀ {a b : R} (p : (G.induce R).Walk a b)
      (ha : (G.induce R).connectedComponentMk a = comp)
      (hb : (G.induce R).connectedComponentMk b = comp),
      (G.induce (componentSet G R comp)).Reachable
        ⟨a.val, a.prop, ha⟩ ⟨b.val, b.prop, hb⟩ := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb
      exact SimpleGraph.Reachable.refl _
    | @cons a a' b hadj q ih =>
      intro ha hb
      have ha' : (G.induce R).connectedComponentMk a' = comp := by
        rw [← ha]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
      have hstep : (G.induce (componentSet G R comp)).Adj
          ⟨a.val, a.prop, ha⟩ ⟨a'.val, a'.prop, ha'⟩ := hadj
      exact hstep.reachable.trans (ih ha' hb)
  exact lift w hu hv

/-- Component-wise coloring: if every connected component of `G.induce R` is `k`-colorable,
then `G.induce R` is `k`-colorable. -/
private lemma colorable_induce_of_components {V : Type} (G : SimpleGraph V) (R : Set V) {k : ℕ}
    (h : ∀ comp : (G.induce R).ConnectedComponent,
      (G.induce (componentSet G R comp)).Colorable k) :
    (G.induce R).Colorable k := by
  let col : ∀ comp : (G.induce R).ConnectedComponent,
      (G.induce (componentSet G R comp)).Coloring (Fin k) :=
    fun comp => Classical.choice (h comp)
  have hcongr : ∀ {c₁ c₂ : (G.induce R).ConnectedComponent} (heq : c₁ = c₂)
      (v : V) (hv : v ∈ componentSet G R c₂),
      col c₂ ⟨v, hv⟩ = col c₁ ⟨v, heq ▸ hv⟩ := by
    rintro c₁ _ rfl v hv
    rfl
  refine ⟨⟨fun x => col ((G.induce R).connectedComponentMk x) ⟨x.val, x.prop, rfl⟩, ?_⟩⟩
  intro x y hxy
  have heq : (G.induce R).connectedComponentMk x = (G.induce R).connectedComponentMk y :=
    SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
  rw [hcongr heq y.val ⟨y.prop, rfl⟩]
  exact (col ((G.induce R).connectedComponentMk x)).valid
    (v := ⟨x.val, x.prop, rfl⟩)
    (w := ⟨y.val, heq ▸ (⟨y.prop, rfl⟩ : y.val ∈ componentSet G R ((G.induce R).connectedComponentMk y))⟩)
    hxy

/-- Walk-crossing lemma: any walk from a vertex outside `P` to a vertex inside `P` crosses an edge
from outside `P` to inside `P`. -/
private lemma walk_exists_crossing {U : Type} {H : SimpleGraph U} {P : U → Prop}
    {a b : U} (p : H.Walk a b) (ha : ¬ P a) (hb : P b) :
    ∃ u v : U, H.Adj u v ∧ ¬ P u ∧ P v := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a a' b hadj q ih =>
    by_cases ha' : P a'
    · exact ⟨a, a', hadj, ha, ha'⟩
    · exact ih ha' hb

/-- In a preconnected induced subgraph `G.induce C`, if `N ⊆ C` is nonempty, then every connected
component of `C \ N` receives an edge from `N`. -/
private lemma exists_adj_mem_of_component_sdiff {V : Type} {G : SimpleGraph V}
    {C N : Set V} (hNC : N ⊆ C) (hNne : N.Nonempty) (hconn : (G.induce C).Preconnected)
    (comp : (G.induce (C \ N)).ConnectedComponent) :
    ∃ w ∈ N, ∃ z ∈ componentSet G (C \ N) comp, G.Adj w z := by
  let C' := componentSet G (C \ N) comp
  obtain ⟨x, hxN⟩ := hNne
  obtain ⟨y, hyC'⟩ := componentSet_nonempty G (C \ N) comp
  have hyC : y ∈ C := (componentSet_subset G (C \ N) comp hyC').1
  obtain ⟨p⟩ := hconn ⟨x, hNC hxN⟩ ⟨y, hyC⟩
  have hxNotC' : x ∉ C' := fun hx' => (componentSet_subset G (C \ N) comp hx').2 hxN
  obtain ⟨u, v, huv, huNot, hvIn⟩ := walk_exists_crossing (P := fun a : C => a.val ∈ C') p hxNotC' hyC'
  have huN : u.val ∈ N := by
    by_contra huNotN
    have huR : u.val ∈ C \ N := ⟨u.prop, huNotN⟩
    obtain ⟨hvR, hvcomp⟩ := hvIn
    have hadjR : (G.induce (C \ N)).Adj ⟨u.val, huR⟩ ⟨v.val, hvR⟩ := huv
    have hucomp : (G.induce (C \ N)).connectedComponentMk ⟨u.val, huR⟩ = comp :=
      (SimpleGraph.ConnectedComponent.eq.mpr hadjR.reachable).trans hvcomp
    exact huNot ⟨huR, hucomp⟩
  exact ⟨u.val, huN, v.val, hvIn, huv⟩

/-- Append a vertex `w` adjacent only to the last vertex of an induced `r`-path to get an
induced `(r + 1)`-path. -/
private def extendPath {V : Type} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (p : pathGraph r ↪g G) (w : V)
    (hw_not : ∀ i : Fin r, p i ≠ w)
    (hw_prev : ∀ i : Fin r, i.val + 1 < r → ¬ G.Adj (p i) w)
    (hw_last : G.Adj (p ⟨r - 1, by omega⟩) w) :
    pathGraph (r + 1) ↪g G := by
  have hinj : Function.Injective (fun j : Fin (r + 1) => if h : j.val < r then p ⟨j.val, h⟩ else w) := by
    intro i j hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hfin : (⟨i.val, hi⟩ : Fin r) = ⟨j.val, hj⟩ := p.inj' hij
      exact Fin.ext (Fin.mk.inj hfin)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hw_not ⟨i.val, hi⟩ hij).elim
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hw_not ⟨j.val, hj⟩ hij.symm).elim
    · exact Fin.ext (by omega)
  refine ⟨⟨fun j => if h : j.val < r then p ⟨j.val, h⟩ else w, hinj⟩, ?_⟩
  intro i j
  change G.Adj (if h : i.val < r then p ⟨i.val, h⟩ else w)
      (if h : j.val < r then p ⟨j.val, h⟩ else w) ↔ (pathGraph (r + 1)).Adj i j
  rw [pathGraph_adj]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [hi, hj, ↓reduceDIte]
    rw [p.map_rel_iff, pathGraph_adj]
  · simp only [hi, hj, ↓reduceDIte]
    have hjr : j.val = r := by omega
    by_cases hlt : i.val + 1 < r
    · constructor
      · intro hadj
        exact (hw_prev ⟨i.val, hi⟩ hlt hadj).elim
      · intro h
        omega
    · have hir : i.val = r - 1 := by omega
      have hfin : (⟨i.val, hi⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hir
      rw [hfin]
      constructor
      · intro _
        left
        omega
      · intro _
        exact hw_last
  · simp only [hi, hj, ↓reduceDIte]
    have hir : i.val = r := by omega
    by_cases hlt : j.val + 1 < r
    · constructor
      · intro hadj
        exact (hw_prev ⟨j.val, hj⟩ hlt hadj.symm).elim
      · intro h
        omega
    · have hjr : j.val = r - 1 := by omega
      have hfin : (⟨j.val, hj⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hjr
      rw [hfin]
      constructor
      · intro _
        right
        omega
      · intro _
        exact hw_last.symm
  · simp only [hi, hj, ↓reduceDIte]
    constructor
    · intro h
      exact (G.loopless.irrefl w h).elim
    · intro h
      omega

private lemma extendPath_apply_lt {V : Type} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (p : pathGraph r ↪g G) (w : V)
    (hw_not : ∀ i : Fin r, p i ≠ w)
    (hw_prev : ∀ i : Fin r, i.val + 1 < r → ¬ G.Adj (p i) w)
    (hw_last : G.Adj (p ⟨r - 1, by omega⟩) w)
    {i : Fin (r + 1)} (hi : i.val < r) :
    extendPath hr p w hw_not hw_prev hw_last i = p ⟨i.val, hi⟩ :=
  dif_pos hi

private lemma extendPath_apply_ge {V : Type} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (p : pathGraph r ↪g G) (w : V)
    (hw_not : ∀ i : Fin r, p i ≠ w)
    (hw_prev : ∀ i : Fin r, i.val + 1 < r → ¬ G.Adj (p i) w)
    (hw_last : G.Adj (p ⟨r - 1, by omega⟩) w)
    {i : Fin (r + 1)} (hi : ¬ i.val < r) :
    extendPath hr p w hw_not hw_prev hw_last i = w :=
  dif_neg hi

/-- Transport a `pathGraph m ↪g G` along an equality `m = n`. -/
private lemma isIndContained_pathGraph_of_eq {V : Type} {G : SimpleGraph V} {m n : ℕ}
    (hmn : m = n) (e : pathGraph m ↪g G) : SimpleGraph.IsIndContained (pathGraph n) G := by
  subst hmn
  exact ⟨e⟩

/-- Gyárfás's Induced-Path Peeling Lemma:
Given a `P_n`-free graph `G` in which every subset of a vertex neighborhood is `c`-colorable,
if `p` is an induced `r`-path (`1 ≤ r`, `r + d = n - 1`) disjoint from a preconnected set `C`
such that only the last vertex `p (r - 1)` has neighbors in `C` (and has at least one), then
`G.induce C` is `(d * c)`-colorable. -/
private lemma gyarfas_peeling {n c : ℕ} (hn : 2 ≤ n) {V : Type} {G : SimpleGraph V}
    (hfree : ¬ SimpleGraph.IsIndContained (pathGraph n) G)
    (hnb : ∀ (v : V) (S : Set V), (∀ u ∈ S, G.Adj v u) → (G.induce S).Colorable c) :
    ∀ (d r : ℕ) (hr : 1 ≤ r), r + d = n - 1 →
      ∀ (p : pathGraph r ↪g G) (C : Set V),
        (G.induce C).Preconnected →
        (∀ i : Fin r, p i ∉ C) →
        (∀ i : Fin r, i.val + 1 < r → ∀ u ∈ C, ¬ G.Adj (p i) u) →
        (∃ u ∈ C, G.Adj (p ⟨r - 1, by omega⟩) u) →
        (G.induce C).Colorable (d * c) := by
  intro d
  induction d with
  | zero =>
    intro r hr1 hrd p C _ hdisj hprev ⟨u, huC, huadj⟩
    have hu_not : ∀ i : Fin r, p i ≠ u := fun i hi => hdisj i (hi ▸ huC)
    have hu_prev : ∀ i : Fin r, i.val + 1 < r → ¬ G.Adj (p i) u :=
      fun i hi => hprev i hi u huC
    let p' := extendPath hr1 p u hu_not hu_prev huadj
    have hrn : r + 1 = n := by omega
    exact (hfree (isIndContained_pathGraph_of_eq hrn p')).elim
  | succ d ih =>
    intro r hr1 hrd p C hconn hdisj hprev ⟨u₀, hu₀C, hu₀adj⟩
    let lastV : V := p ⟨r - 1, by omega⟩
    let N_C : Set V := {u ∈ C | G.Adj lastV u}
    let R : Set V := C \ N_C
    have hNC_sub : N_C ⊆ C := fun _ hu => hu.1
    have hNC_ne : N_C.Nonempty := ⟨u₀, hu₀C, hu₀adj⟩
    have hcol_NC : (G.induce N_C).Colorable c :=
      hnb lastV N_C (fun _ hu => hu.2)
    have hcol_R : (G.induce R).Colorable (d * c) := by
      apply colorable_induce_of_components
      intro comp
      let C' := componentSet G R comp
      have hC'_sub_R : C' ⊆ R := componentSet_subset G R comp
      have hC'_sub_C : C' ⊆ C := fun u hu => (hC'_sub_R hu).1
      obtain ⟨w, hwNC, z, hzC', hwz⟩ :=
        exists_adj_mem_of_component_sdiff hNC_sub hNC_ne hconn comp
      have hw_not : ∀ i : Fin r, p i ≠ w := fun i hi => hdisj i (hi ▸ hwNC.1)
      have hw_prev : ∀ i : Fin r, i.val + 1 < r → ¬ G.Adj (p i) w :=
        fun i hi => hprev i hi w hwNC.1
      let p' := extendPath hr1 p w hw_not hw_prev hwNC.2
      have hdisj' : ∀ i : Fin (r + 1), p' i ∉ C' := by
        intro i hiC'
        by_cases hir : i.val < r
        · rw [extendPath_apply_lt hr1 p w hw_not hw_prev hwNC.2 hir] at hiC'
          exact hdisj ⟨i.val, hir⟩ (hC'_sub_C hiC')
        · rw [extendPath_apply_ge hr1 p w hw_not hw_prev hwNC.2 hir] at hiC'
          exact (hC'_sub_R hiC').2 hwNC
      have hprev' : ∀ i : Fin (r + 1), i.val + 1 < r + 1 → ∀ u ∈ C', ¬ G.Adj (p' i) u := by
        intro i hi u huC'
        have hir : i.val < r := by omega
        rw [extendPath_apply_lt hr1 p w hw_not hw_prev hwNC.2 hir]
        by_cases hlt : i.val + 1 < r
        · exact hprev ⟨i.val, hir⟩ hlt u (hC'_sub_C huC')
        · have heq : (⟨i.val, hir⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          intro hadj
          exact (hC'_sub_R huC').2 ⟨hC'_sub_C huC', hadj⟩
      have hlast' : ∃ u ∈ C', G.Adj (p' ⟨r + 1 - 1, by omega⟩) u := by
        refine ⟨z, hzC', ?_⟩
        rw [extendPath_apply_ge hr1 p w hw_not hw_prev hwNC.2 (by dsimp; omega)]
        exact hwz
      exact ih (r + 1) (by omega) (by omega) p' C'
        (preconnected_componentSet G R comp) hdisj' hprev' hlast'
    have hcomb := colorable_induce_union_sdiff C N_C hcol_NC hcol_R
    have hmul : c + d * c = (d + 1) * c := by ring
    rwa [hmul] at hcomb

/-- Main inductive theorem: for `n ≥ 2`, every `P_n`-free, `K_{ω+1}`-free graph is
`(gyarfasBound n ω)`-colorable. -/
private lemma colorable_of_cliqueFree_of_not_path {n : ℕ} (hn : 2 ≤ n) :
    ∀ ω : ℕ, ∀ {V : Type} (G : SimpleGraph V),
      ¬ SimpleGraph.IsIndContained (pathGraph n) G →
      G.CliqueFree (ω + 1) →
      G.Colorable (gyarfasBound n ω) := by
  intro ω
  induction ω with
  | zero =>
    intro V G _ hcf
    have hE : IsEmpty V := by
      refine ⟨fun v => ?_⟩
      exact hcf {v} (SimpleGraph.isNClique_singleton.mpr rfl)
    exact ⟨⟨fun v => hE.elim v, fun {a} => hE.elim a⟩⟩
  | succ ω ih =>
    intro V G hfree hcf
    classical
    have hnb : ∀ (v : V) (S : Set V), (∀ u ∈ S, G.Adj v u) →
        (G.induce S).Colorable (gyarfasBound n ω) := fun v S hS =>
      ih (G.induce S) (not_isIndContained_induce S hfree)
        (cliqueFree_induce_of_subset_neighbor hcf v S hS)
    have huniv : (G.induce (Set.univ : Set V)).Colorable (1 + (n - 2) * gyarfasBound n ω) := by
      apply colorable_induce_of_components
      intro comp₀
      let C₀ := componentSet G Set.univ comp₀
      obtain ⟨v₀, hv₀C₀⟩ := componentSet_nonempty G Set.univ comp₀
      have hconn₀ : (G.induce C₀).Preconnected := preconnected_componentSet G Set.univ comp₀
      have hcol_v₀ : (G.induce ({v₀} : Set V)).Colorable 1 :=
        ⟨⟨fun _ => 0, fun {a b} hab => by
          have hab' : G.Adj a.val b.val := hab
          have h1 : a.val = v₀ := a.prop
          have h2 : b.val = v₀ := b.prop
          rw [h1, h2] at hab'
          exact (G.loopless.irrefl v₀ hab').elim⟩⟩
      have hcol_rest : (G.induce (C₀ \ {v₀})).Colorable ((n - 2) * gyarfasBound n ω) := by
        apply colorable_induce_of_components
        intro comp
        let C := componentSet G (C₀ \ {v₀}) comp
        obtain ⟨w, hw, z, hzC, hwz⟩ :=
          exists_adj_mem_of_component_sdiff
            (Set.singleton_subset_iff.mpr hv₀C₀) (Set.singleton_nonempty v₀) hconn₀ comp
        have hwv₀ : w = v₀ := hw
        rw [hwv₀] at hwz
        let p : pathGraph 1 ↪g G :=
          ⟨⟨fun _ => v₀, fun _ _ _ => Subsingleton.elim _ _⟩,
           fun {a b} => by
             simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩
        have hdisj : ∀ i : Fin 1, p i ∉ C := by
          intro i hiC
          exact (componentSet_subset G (C₀ \ {v₀}) comp hiC).2 rfl
        have hprev : ∀ i : Fin 1, i.val + 1 < 1 → ∀ u ∈ C, ¬ G.Adj (p i) u := by
          intro i hi
          omega
        have hlast : ∃ u ∈ C, G.Adj (p ⟨1 - 1, by omega⟩) u := ⟨z, hzC, hwz⟩
        exact gyarfas_peeling hn hfree hnb (n - 2) 1 (by omega) (by omega) p C
          (preconnected_componentSet G (C₀ \ {v₀}) comp) hdisj hprev hlast
      exact colorable_induce_union_sdiff C₀ {v₀} hcol_v₀ hcol_rest
    obtain ⟨c⟩ := huniv
    exact ⟨⟨fun v => c ⟨v, trivial⟩,
      fun {u v} h => c.valid (v := ⟨u, trivial⟩) (w := ⟨v, trivial⟩) h⟩⟩

/-- Any finite graph is `(G.cliqueNum + 1)`-clique-free. -/
private lemma cliqueFree_cliqueNum_succ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro t ht
  have hle : t.card ≤ G.cliqueNum := ht.isClique.card_le_cliqueNum
  have hcard : t.card = G.cliqueNum + 1 := ht.card_eq
  omega

theorem gyarfas_path_proof (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  match n with
  | 0 =>
    refine ⟨fun _ => 0, ?_⟩
    intro V _ _ G _ hfree
    exfalso
    exact hfree ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun {a} => Fin.elim0 a⟩⟩
  | 1 =>
    refine ⟨fun _ => 0, ?_⟩
    intro V _ _ G _ hfree
    have hV : IsEmpty V := by
      by_contra h
      rw [not_isEmpty_iff] at h
      obtain ⟨v⟩ := h
      exact hfree ⟨⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩,
        fun {a b} => by simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩⟩
    simp
  | n + 2 =>
    refine ⟨gyarfasBound (n + 2), ?_⟩
    intro V _ _ G _ hfree
    have hcol : G.Colorable (gyarfasBound (n + 2) G.cliqueNum) :=
      colorable_of_cliqueFree_of_not_path (by omega) G.cliqueNum G hfree
        (cliqueFree_cliqueNum_succ G)
    exact hcol.chromaticNumber_le

end GyarfasPathProof

theorem OMA.solution :
    type_of% @GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path :=
  GyarfasPathProof.gyarfas_path_proof
