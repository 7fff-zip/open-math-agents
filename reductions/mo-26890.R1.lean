import OMAStatements.S_mo_26890
import Mathlib.Logic.Equiv.Fintype

-- Partial reduction of mo-26890, credit @LDJAI.


namespace TrailOrdering

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A complete graph with some disjoint edges removed can accommodate any ordered
list of distinct vertices as long as one spare vertex is available. -/
theorem spare_vertex_trail (hub : V)
    (uniqueMissing : ∀ x y z : V, x ≠ y → x ≠ z → ¬ G.Adj x y →
      ¬ G.Adj x z → y = z)
    (rest : List V) :
    ∀ a : V, (a :: rest).Nodup → hub ∉ a :: rest →
      ∃ (b : V) (w : G.Walk a b), w.IsTrail ∧ (a :: rest).Sublist w.support ∧
        ∀ x y : V, s(x, y) ∈ w.edges →
          (x ∈ a :: rest ∧ y ∈ a :: rest) ∨
          (x = hub ∧ y ∈ a :: rest ∧
            ∃ z ∈ a :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: rest ∧
            ∃ z ∈ a :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
  classical
  induction rest with
  | nil =>
    intro a _ _
    refine ⟨a, .nil, by simp, by simp, ?_⟩
    simp
  | cons b rest ih =>
    intro a hn hh
    rw [List.nodup_cons] at hn
    have hat : a ∉ b :: rest := hn.1
    have hhb : hub ∉ b :: rest := fun h => hh (List.mem_cons_of_mem _ h)
    have hab : a ≠ b := by
      intro h
      subst a
      exact hat (by simp)
    have hah : a ≠ hub := by
      intro h
      subst a
      exact hh (by simp)
    have hbh : b ≠ hub := by
      intro h
      subst b
      exact hhb (by simp)
    obtain ⟨c, w, hw, hs, he⟩ := ih b hn.2 hhb
    have hloc : ∀ x y : V, s(x,y) ∈ w.edges →
          (x ∈ a :: b :: rest ∧ y ∈ a :: b :: rest) ∨
          (x = hub ∧ y ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, y ≠ z ∧ ¬ G.Adj y z) ∨
          (y = hub ∧ x ∈ a :: b :: rest ∧
            ∃ z ∈ a :: b :: rest, x ≠ z ∧ ¬ G.Adj x z) := by
      intro x y h
      rcases he x y h with h | h | h
      · exact Or.inl ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
      · obtain ⟨rfl, hy, z, hz, hyz, hnadj⟩ := h
        exact Or.inr (Or.inl ⟨rfl, List.mem_cons_of_mem _ hy, z,
          List.mem_cons_of_mem _ hz, hyz, hnadj⟩)
      · obtain ⟨rfl, hx, z, hz, hxz, hnadj⟩ := h
        exact Or.inr (Or.inr ⟨rfl, List.mem_cons_of_mem _ hx, z,
          List.mem_cons_of_mem _ hz, hxz, hnadj⟩)
    have haedge : ∀ y : V, s(a,y) ∉ w.edges := by
      intro y h
      rcases he a y h with h | h | h
      · exact hat h.1
      · exact hah h.1
      · exact hat h.2.1
    by_cases h : G.Adj a b
    · refine ⟨c, .cons h w, hw.cons h (haedge b), ?_, ?_⟩
      · exact hs.cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inl ⟨by simp, by simp⟩
        · exact hloc x y hxy
    · have h1 : G.Adj a hub := by
        by_contra hh'
        exact hbh (uniqueMissing a b hub hab hah h hh')
      have h2 : G.Adj hub b := by
        by_contra hh'
        exact hah (uniqueMissing b a hub hab.symm hbh
          (fun hb => h hb.symm) (fun hb => hh' hb.symm))
      have hhbe : s(hub,b) ∉ w.edges := by
        intro hhbe
        rcases he hub b hhbe with h' | h' | h'
        · exact hhb h'.1
        · obtain ⟨_, _, z, hz, hbz, hbn⟩ := h'
          have haz : a = z := uniqueMissing b a z hab.symm hbz
            (fun hb => h hb.symm) hbn
          exact hat (haz.symm ▸ hz)
        · exact hbh h'.1
      have hahe : s(a,hub) ∉ (Walk.cons h2 w).edges := by
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, haedge hub⟩
        simp [hab, hah]
      refine ⟨c, .cons h1 (.cons h2 w), (hw.cons h2 hhbe).cons h1 hahe, ?_, ?_⟩
      · exact (hs.cons hub).cons_cons a
      · intro x y hxy
        simp only [Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hxy | hxy | hxy
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, by simp, b, by simp, hab, h⟩)
          · exact Or.inr (Or.inl ⟨rfl, by simp, b, by simp, hab, h⟩)
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
          · exact Or.inr (Or.inr ⟨rfl, by simp, a, by simp, hab.symm, fun h' => h h'.symm⟩)
        · exact hloc x y hxy


/-- The exact conjecture holds when the graph has at most one more vertex than
the number of requested terminals. -/
theorem small_order (k n : ℕ) (hk : 0 < k) (hn : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k)
    (terminals : Fin (k + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (walk : G.Walk a b), walk.IsTrail ∧
      (List.ofFn (fun i : Fin (k + 1) => terminals i)).Sublist walk.support := by
  classical
  have hnk : k + 1 ≤ n := by
    simpa using Fintype.card_le_of_injective terminals terminals.injective
  let L := List.ofFn (fun i : Fin (k + 1) => terminals i)
  have hL : L.Nodup := List.nodup_ofFn.mpr terminals.injective
  have hlen : L.length = k + 1 := by simp [L]
  have hne : L ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hd (x : Fin n) : k ≤ G.degree x := by
    let z : Fin (k + 1) := ⟨0, by omega⟩
    let o : Fin (k + 1) := ⟨1, by omega⟩
    have hzo : z ≠ o := by
      intro h
      have := congrArg Fin.val h
      simp [z, o] at this
    by_cases hx : x = terminals z
    · apply (hc x (terminals o)).le_degree
      intro he
      exact hzo (terminals.injective (hx.symm.trans he))
    · exact (hc x (terminals z)).le_degree hx
  have hcompl (x : Fin n) : Gᶜ.degree x ≤ 1 := by
    rw [G.degree_compl]
    simp only [Fintype.card_fin]
    have := hd x
    omega
  have huniq (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyn : ¬G.Adj x y) (hzn : ¬G.Adj x z) : y = z := by
    apply Finset.card_le_one.mp (hcompl x) y ?_ z ?_
    · exact ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hyn⟩)
    · exact ((Gᶜ).mem_neighborFinset x z).mpr ((G.compl_adj x z).mpr ⟨hxz, hzn⟩)
  by_cases hsame : n = k + 1
  · have hfull (x y : Fin n) (hxy : x ≠ y) : G.Adj x y := by
      by_contra hnadj
      have hzero : Gᶜ.degree x = 0 := by
        rw [G.degree_compl]
        simp only [Fintype.card_fin]
        have := hd x
        omega
      have hm : y ∈ Gᶜ.neighborFinset x :=
        ((Gᶜ).mem_neighborFinset x y).mpr ((G.compl_adj x y).mpr ⟨hxy, hnadj⟩)
      have hh : (Gᶜ.neighborFinset x).card = 0 := hzero
      rw [Finset.card_eq_zero.mp hh] at hm
      exact Finset.notMem_empty y hm
    have hchain : L.IsChain G.Adj :=
      (hL.imp (fun h => hfull _ _ h)).isChain
    let w := Walk.ofSupport L hne hchain
    have hw : w.support = L := Walk.support_ofSupport hne hchain
    refine ⟨_, _, w, ?_, ?_⟩
    · apply Walk.IsPath.isTrail
      rw [Walk.isPath_def, hw]
      exact hL
    · change L.Sublist w.support
      rw [hw]
  · have hcard : L.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
      rw [List.toFinset_card_of_nodup hL, hlen, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨hub, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hh' : hub ∉ L := by simpa using hh
    cases hlist : L with
    | nil => exact False.elim (hne hlist)
    | cons a rest =>
      obtain ⟨b, w, hw, hs, _⟩ :=
        spare_vertex_trail G hub huniq rest a (hlist ▸ hL) (hlist ▸ hh')
      refine ⟨a, b, w, hw, ?_⟩
      change L.Sublist w.support
      rw [hlist]
      exact hs


/-- Trim a trail at the first requested terminal without losing the ordered list. -/
theorem trim_start {u v : V} (p : G.Walk u v) (a : V) (rest : List V) :
    p.IsTrail → (a :: rest).Sublist p.support →
      ∃ q : G.Walk a v, q.IsTrail ∧ (a :: rest).Sublist q.support := by
  induction p with
  | nil =>
    intro ht hs
    have ha := hs.subset (by simp : a ∈ a :: rest)
    simp at ha
    subst a
    exact ⟨.nil, ht, hs⟩
  | @cons u v w h p ih =>
    intro ht hs
    by_cases hu : a = u
    · subst a
      exact ⟨.cons h p, ht, hs⟩
    · rw [Walk.support_cons, List.cons_sublist_cons'] at hs
      rcases hs with hs | ⟨hh, _⟩
      · exact ih ht.of_cons hs
      · exact False.elim (hu hh)

/-- A successful routing of the suffix avoiding its initial edge can be
extended by that edge. -/
theorem prepend_edge (a b : V) (rest : List V) (hab : G.Adj a b)
    (h : ∃ (u v : V) (p : (G.deleteEdges {s(a,b)}).Walk u v),
      p.IsTrail ∧ (b :: rest).Sublist p.support) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      (a :: b :: rest).Sublist p.support := by
  classical
  obtain ⟨u, v, p, ht, hs⟩ := h
  let H := G.deleteEdges {s(a,b)}
  obtain ⟨q, hq, hqs⟩ := trim_start H p b rest ht hs
  let r := q.mapLe (G.deleteEdges_le {s(a,b)})
  have hr : r.IsTrail := hq.mapLe _
  have hre : s(a,b) ∉ r.edges := by
    intro hm
    have hm' : s(a,b) ∈ q.edges := by
      simpa [r, Walk.edges_mapLe_eq_edges] using hm
    have he := q.edges_subset_edgeSet hm'
    change s(a,b) ∈ (G.deleteEdges {s(a,b)}).edgeSet at he
    simp [edgeSet_deleteEdges] at he
  refine ⟨a, v, .cons hab r, hr.cons hab hre, ?_⟩
  simp only [Walk.support_cons, List.cons_sublist_cons]
  simpa [r, Walk.support_mapLe_eq_support] using hqs

/-- If the conjecture holds at k, it holds at k+1 for sequences whose first
requested transition is an edge. In particular the known even case reduces
the odd case to nonadjacent end pairs. -/
theorem successor_front (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n) (hadj : G.Adj (t 0) (t (Fin.succ 0))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  let t' : Fin (k + 1) ↪ Fin n :=
    ⟨fun i => t i.succ, fun _ _ h => Fin.succ_injective _ (t.injective h)⟩
  have hc' : (G.deleteEdges {s(t 0,t (Fin.succ 0))}).IsEdgeConnected k :=
    (SimpleGraph.isEdgeConnected_add_one (G := G) (Nat.ne_of_gt hk)).mp hc _
  obtain ⟨u, v, q, hq, hqs⟩ := H _ hc' t'
  rw [List.ofFn_succ] at hqs
  rw [List.ofFn_succ, List.ofFn_succ]
  exact prepend_edge G (t 0) (t (Fin.succ 0))
    (List.ofFn (fun i : Fin k => t i.succ.succ)) hadj ⟨u, v, q, hq, hqs⟩


/-- The first and last vertices of a nonclosed walk occur in that order. -/
theorem endpoints_sublist {a b : V} (p : G.Walk a b) (hne : a ≠ b) :
    [a,b].Sublist p.support := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons h q =>
    exact (List.singleton_sublist.mpr q.end_mem_support).cons_cons _

theorem base_one (n : ℕ) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected 1)
    (t : Fin (1 + 1) ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  classical
  have hne : t 0 ≠ t (Fin.succ 0) := by
    intro he
    have h := t.injective he
    exact (by decide : (0 : Fin 2) ≠ Fin.succ 0) h
  obtain ⟨p,hp⟩ := ((hc (t 0) (t (Fin.succ 0))).reachable (by decide)).exists_isPath
  refine ⟨_, _, p, hp.isTrail, ?_⟩
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact endpoints_sublist G p hne

/-- Reversing an indexed vertex sequence reverses its list representation. -/
theorem ofFn_rev {m : ℕ} (t : Fin m → V) :
    List.ofFn (fun i => t i.rev) = (List.ofFn t).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

/-- The last-edge variant follows by reversing the terminal order and trail. -/
theorem successor_back (k n : ℕ) (hk : 0 < k)
    (H : ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k + 1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
          (List.ofFn (fun i => t i)).Sublist p.support)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k + 1))
    (t : Fin (k + 2) ↪ Fin n)
    (hadj : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧
      (List.ofFn (fun i => t i)).Sublist p.support := by
  let tr : Fin (k + 2) ↪ Fin n :=
    ⟨fun i => t i.rev, fun _ _ h => Fin.rev_injective (t.injective h)⟩
  obtain ⟨a,b,p,hp,hs⟩ := successor_front k n hk H G hc tr hadj
  refine ⟨b,a,p.reverse,hp.reverse p,?_⟩
  have hrev : List.ofFn (fun i => tr i) = (List.ofFn (fun i => t i)).reverse :=
    ofFn_rev (fun i => t i)
  rw [hrev] at hs
  rw [Walk.support_reverse]
  simpa using hs.reverse

end TrailOrdering



namespace TrailOrdering.ShortPrefix
open SimpleGraph

/-- The endpoints are adjacent or share a neighbor. -/
theorem near_of_order (k n : ℕ) (size : n ≤ 2*k+1)
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected k) (a b : Fin n) (hne : a ≠ b) :
    (G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b) := by
  classical
  by_cases hab : G.Adj a b
  · exact Or.inl hab
  right
  by_contra h
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c ha hb
    exact h ⟨c,(G.mem_neighborFinset _ _).mp ha,((G.mem_neighborFinset _ _).mp hb).symm⟩
  have avoid : Disjoint (A ∪ B) ({a,b} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro c hc h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl <;> rcases Finset.mem_union.mp hc with h | h
    · exact ((G.mem_neighborFinset _ _).mp h).ne rfl
    · exact hab ((G.mem_neighborFinset _ _).mp h).symm
    · exact hab ((G.mem_neighborFinset _ _).mp h)
    · exact ((G.mem_neighborFinset _ _).mp h).ne rfl
  have total := Finset.card_le_univ ((A ∪ B) ∪ {a,b})
  rw [Finset.card_union_of_disjoint avoid,Finset.card_union_of_disjoint dis] at total
  simp [hne] at total
  have ha : k ≤ A.card := (hc a b).le_degree hne
  have hb : k ≤ B.card := (hc b a).le_degree hne.symm
  omega

/-- Concatenate the prefix and the trimmed suffix, deleting exactly the
prefix's edges when applying the smaller routing result. -/
theorem advance (k n : ℕ) (loc : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ s m t, s ≠ m → m ≠ t → s ≠ t → ((G.Adj s m ∨ ∃ c, G.Adj s c ∧ G.Adj c m) ∨ (G.Adj m t ∨ ∃ c, G.Adj m c ∧ G.Adj c t)) →
      ∃ p : G.Walk s t, p.IsTrail ∧ [s,m,t].Sublist p.support ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k)) (previous : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k) →
    ∀ t : Fin (k+1) ↪ Fin n,
      ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support))
    (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k+2)) (term : Fin (k+3) ↪ Fin n)
    (near : (G.Adj (term 0) (term (Fin.succ 0)) ∨ ∃ c, G.Adj (term 0) c ∧ G.Adj c (term (Fin.succ 0))) ∨
      (G.Adj (term (Fin.succ 0)) (term (Fin.succ (Fin.succ 0))) ∨ ∃ c, G.Adj (term (Fin.succ 0)) c ∧ G.Adj c (term (Fin.succ (Fin.succ 0))))) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn term).Sublist w.support := by
  classical
  let s := term 0
  let m := term (Fin.succ 0)
  let t := term (Fin.succ (Fin.succ 0))
  obtain ⟨p,ht,hs,hd⟩ := loc n G hc s m t
    (fun h => by have e := congrArg Fin.val (term.injective h); simp at e)
    (fun h => by have e := congrArg Fin.val (term.injective h); simp [Nat.mod_eq_of_lt (by omega : 2 < k+3)] at e)
    (fun h => by have e := congrArg Fin.val (term.injective h); simp [Nat.mod_eq_of_lt (by omega : 2 < k+3)] at e) near
  let E : Set (Sym2 (Fin n)) := p.edges.toFinset
  let H := G.deleteEdges E
  let term' : Fin (k+1) ↪ Fin n := ⟨fun i => term i.succ.succ,
    fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ (term.injective h))⟩
  obtain ⟨a,b,w,hw,hsub⟩ := previous n H hd term'
  let rest := List.ofFn (fun i : Fin k => term i.succ.succ.succ)
  rw [List.ofFn_succ] at hsub
  obtain ⟨q,hq,hqs⟩ := trim_start H w t rest hw hsub
  let r := q.mapLe (G.deleteEdges_le E)
  have qr : r.IsTrail := hq.mapLe _
  have dis : p.edges.Disjoint r.edges := by
    intro e he hm
    have hq' : e ∈ q.edges := by simpa [r,Walk.edges_mapLe_eq_edges] using hm
    have hem := q.edges_subset_edgeSet hq'
    change e ∈ (G.deleteEdges E).edgeSet at hem
    rw [edgeSet_deleteEdges] at hem
    exact hem.2 (List.mem_toFinset.mpr he)
  refine ⟨s,b,p.append r,(Walk.isTrail_append _ _).mpr ⟨ht,qr,dis⟩,?_⟩
  have hrs : (t :: rest).Sublist r.support := by simpa [r,Walk.support_mapLe_eq_support] using hqs
  rw [← r.cons_tail_support, List.cons_sublist_cons] at hrs
  rw [Walk.support_append, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  exact hs.append hrs

theorem within_order (k n : ℕ) (loc : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ s m t, s ≠ m → m ≠ t → s ≠ t → ((G.Adj s m ∨ ∃ c, G.Adj s c ∧ G.Adj c m) ∨ (G.Adj m t ∨ ∃ c, G.Adj m c ∧ G.Adj c t)) →
      ∃ p : G.Walk s t, p.IsTrail ∧ [s,m,t].Sublist p.support ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k)) (previous : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k) →
    ∀ t : Fin (k+1) ↪ Fin n,
      ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support))
    (size : n ≤ 2*(k+2)+1) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected (k+2))
    (term : Fin (k+3) ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn term).Sublist w.support := by
  apply advance k n loc previous G hc term
  left
  apply near_of_order _ _ size G hc
  intro h
  have e := congrArg Fin.val (term.injective h)
  simp at e

end TrailOrdering.ShortPrefix
namespace TrailOrdering.ShortPrefix
open SimpleGraph

/-- The distinct-four-vertices, simple-graph specialization of Okamura's
specified-edge theorem. This file uses the result as an explicit hypothesis. -/
private theorem orderedToEnd {V : Type*} {G : SimpleGraph V} {a m b : V}
    (p : G.Walk a b) (ne : m ≠ b) (hm : m ∈ p.support) : [m,b].Sublist p.support := by
  induction p with
  | nil => simp at hm; exact (ne hm).elim
  | @cons x y z h q ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst m
      exact (List.singleton_sublist.mpr q.end_mem_support).cons_cons x
    · exact (ih ne h).cons x

private theorem orderedThree {V : Type*} {G : SimpleGraph V} {a m b : V}
    (p : G.Walk a b) (ham : a ≠ m) (hmb : m ≠ b) (hm : m ∈ p.support) :
    [a,m,b].Sublist p.support := by
  cases p with
  | nil => simp at hm; exact (ham hm.symm).elim
  | cons h q =>
    exact (orderedToEnd q hmb ((List.mem_cons.mp hm).resolve_left ham.symm)).cons_cons a

private theorem turn {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {s m t : V}
    (h : (∃ p : G.Walk s t, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 (V)))).IsEdgeConnected k)) : (∃ p : G.Walk t s, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 (V)))).IsEdgeConnected k) := by
  obtain ⟨p,ht,hm,hc⟩ := h
  exact ⟨p.reverse,ht.reverse _,by simpa using hm,by simpa using hc⟩

private theorem direct {k n : ℕ} (hk : 0 < k) (paper : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
      G.Adj u v → G.Adj v s →
      ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected (k)))
    {G : SimpleGraph (Fin n)} (hc : G.IsEdgeConnected (k+2)) {s m t : Fin n}
    (hsm : s ≠ m) (hmt : m ≠ t) (hst : s ≠ t) (adj : G.Adj s m) : (∃ p : G.Walk s t, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k) := by
  classical
  have deg := (hc m s).le_degree hsm.symm
  have size : ({s,t} : Finset (Fin n)).card < (G.neighborFinset m).card := by
    rw [card_neighborFinset_eq_degree]
    simp [hst]
    omega
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  have wa := ((G.mem_neighborFinset _ _).mp hw).symm
  have hn' : w ≠ s ∧ w ≠ t := by simpa using hn
  obtain ⟨p,ht,he,hd⟩ := paper n G hc s t w m hst hn'.1.symm hsm hn'.2.symm hmt.symm
    wa.ne wa adj.symm
  exact ⟨p,ht,p.snd_mem_support_of_mem_edges he,hd⟩

private theorem two {k n : ℕ} (paper : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
      G.Adj u v → G.Adj v s →
      ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected (k))) {G : SimpleGraph (Fin n)}
    (hc : G.IsEdgeConnected (k+2)) {s m t c : Fin n}
    (hsm : s ≠ m) (hmt : m ≠ t) (hst : s ≠ t) (other : ¬G.Adj t m)
    (sc : G.Adj s c) (cm : G.Adj c m) : (∃ p : G.Walk s t, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k) := by
  have htc : t ≠ c := fun h => other (h ▸ cm)
  obtain ⟨p,ht,he,hd⟩ := paper n G hc s t m c hst hsm sc.ne hmt.symm htc
    cm.ne.symm cm.symm sc.symm
  exact ⟨p,ht,p.fst_mem_support_of_mem_edges he,hd⟩

theorem fromSpecified (k : ℕ) (hk : 0 < k) (paper : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
      G.Adj u v → G.Adj v s →
      ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected (k))) : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (k+2) →
    ∀ s m t, s ≠ m → m ≠ t → s ≠ t → ((G.Adj s m ∨ ∃ c, G.Adj s c ∧ G.Adj c m) ∨ (G.Adj m t ∨ ∃ c, G.Adj m c ∧ G.Adj c t)) →
      ∃ p : G.Walk s t, p.IsTrail ∧ [s,m,t].Sublist p.support ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k) := by
  intro n G hc s m t hsm hmt hst hnear
  have w : (∃ p : G.Walk s t, p.IsTrail ∧ m ∈ p.support ∧
    (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected k) := by
    by_cases gs : G.Adj s m
    · exact direct hk paper hc hsm hmt hst gs
    by_cases gt : G.Adj t m
    · exact turn (direct hk paper hc hmt.symm hsm.symm hst.symm gt)
    rcases hnear with (gs' | ⟨c,sc,cm⟩) | (gt' | ⟨c,mc,ct⟩)
    · exact (gs gs').elim
    · exact two paper hc hsm hmt hst gt sc cm
    · exact (gt gt'.symm).elim
    · exact turn (two paper hc hmt.symm hsm.symm hst.symm gs ct.symm mc.symm)
  obtain ⟨p,ht,hm,hd⟩ := w
  exact ⟨p,ht,orderedThree p hsm hmt hm,hd⟩

/-- The seven-edge-connected claim up to fifteen vertices, conditional on
two explicit, published mathematical inputs. -/
theorem seven_fifteen (specified : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (5+2) →
    ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
      G.Adj u v → G.Adj v s →
      ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
        (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected (5))) (five : (∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (5) →
    ∀ t : Fin (5+1) ↪ Fin n,
      ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support))
    (n : ℕ) (hn : n ≤ 15) (G : SimpleGraph (Fin n)) (hc : G.IsEdgeConnected 7)
    (t : Fin 8 ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support :=
  within_order 5 n (fromSpecified 5 (by decide) specified) five hn G hc t

end TrailOrdering.ShortPrefix

namespace TrailOrdering
open SimpleGraph
/-- A trail through one additional terminal also certifies the shorter order. -/
theorem dropExtra (k n : ℕ) (hn : k+1 < n) (G : SimpleGraph (Fin n))
    (larger : ∀ t : Fin (k+2) ↪ Fin n, ∃ (a b : Fin n) (w : G.Walk a b),
      w.IsTrail ∧ (List.ofFn t).Sublist w.support) (t : Fin (k+1) ↪ Fin n) :
    ∃ (a b : Fin n) (w : G.Walk a b), w.IsTrail ∧ (List.ofFn t).Sublist w.support := by
  classical
  have ns : ¬Function.Surjective t := by
    intro h
    have := Fintype.card_le_of_surjective t h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨x,hx⟩ : ∃ x, x ∉ Set.range t := by simpa [Function.Surjective] using ns
  let t' : Fin (k+2) ↪ Fin n :=
    ⟨Fin.cons x t, Fin.cons_injective_of_injective hx t.injective⟩
  obtain ⟨a,b,w,ht,hs⟩ := larger t'
  have eq : List.ofFn t' = x :: List.ofFn t := by
    rw [List.ofFn_succ]
    simp [t']
  rw [eq] at hs
  exact ⟨a,b,w,ht,(List.sublist_cons_self _ _).trans hs⟩


end TrailOrdering

namespace OMA.R_mo_26890_R1
open SimpleGraph TrailOrdering TrailOrdering.ShortPrefix

/-- Published even case above the range of the elementary small-order theorem. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 0 < k → k % 2 = 0 → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k+1) ↪ Fin n,
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

/-- Published odd base cases, restricted to nonadjacent end pairs. -/
def H2 : Prop :=
  ∀ (k n : ℕ), (hk : k = 3 ∨ k = 5) → k + 2 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
      ∀ t : Fin (k+1) ↪ Fin n,
        ¬ G.Adj (t 0) (t ⟨1, by omega⟩) →
        ¬ G.Adj (t ((0 : Fin (k+1)).rev)) (t ((⟨1, by omega⟩ : Fin (k+1)).rev)) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

/-- Okamura (Ars Combinatoria 61, 2001, theorem 1), four distinct vertices. -/
def H3 : Prop :=
  ∀ (j : ℕ), 3 ≤ j → j % 2 = 1 →
    ∀ n (G : SimpleGraph (Fin n)), G.IsEdgeConnected (j+2) →
      ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
        G.Adj u v → G.Adj v s →
        ∃ p : G.Walk s t, p.IsTrail ∧ s(u,v) ∈ p.edges ∧
          (G.deleteEdges (p.edges.toFinset : Set (Sym2 (Fin n)))).IsEdgeConnected j

/-- Remaining odd case with exact connectivity and distant transitions at both ends. -/
def H4 : Prop :=
  ∀ (k n : ℕ), (hk : 7 ≤ k) → k % 2 = 1 → 2*k+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k → ¬G.IsEdgeConnected (k+1) →
      ∀ t : Fin (k+1) ↪ Fin n,
        (∀ i : Fin 2,
          ¬ (G.Adj (t ⟨i.val, by omega⟩) (t ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (t ⟨i.val, by omega⟩) c ∧ G.Adj c (t ⟨i.val+1, by omega⟩))) →
        (∀ i : Fin 2,
          ¬ (G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev)
              (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev) ∨
            ∃ c, G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev) c ∧
              G.Adj c (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev))) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_26890.main := by
  intro even base paper remaining k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk G hc t
    by_cases small : n ≤ k+2
    · exact small_order k n hk small G hc t
    by_cases parity : k % 2 = 0
    · exact even k n hk parity (by omega) G hc t
    cases k with
    | zero => omega
    | succ k =>
      by_cases hz : k = 0
      · subst k
        exact base_one n G hc t
      have prev : ∀ F : SimpleGraph (Fin n), F.IsEdgeConnected k →
        ∀ u : Fin (k+1) ↪ Fin n,
          ∃ (a b : Fin n) (p : F.Walk a b), p.IsTrail ∧ (List.ofFn u).Sublist p.support :=
        fun F hf u => ih k (by omega) n (by omega) F hf u
      by_cases hf : G.Adj (t 0) (t (Fin.succ 0))
      · exact successor_front k n (by omega) prev G hc t hf
      by_cases hb : G.Adj (t ((0 : Fin (k+2)).rev)) (t ((Fin.succ 0).rev))
      · exact successor_back k n (by omega) prev G hc t hb
      by_cases hbase : k+1 = 3 ∨ k+1 = 5
      · exact base (k+1) n hbase (by omega) G hc t hf hb
      have kbig : 7 ≤ k+1 := by omega
      by_cases higher : G.IsEdgeConnected (k+2)
      · apply dropExtra (k+1) n (by omega) G _ t
        intro u
        by_cases hs : n ≤ k+4
        · exact small_order (k+2) n (by omega) hs G higher u
        · exact even (k+2) n (by omega) (by omega) (by omega) G higher u
      cases k with
      | zero => omega
      | succ j =>
        have jpos : 0 < j := by omega
        have localPrefix := fromSpecified j jpos (paper j (by omega) (by omega))
        have smaller := fun n F hF u => ih j (by omega) n jpos F hF u
        by_cases size : n ≤ 2*(j+2)+1
        · exact within_order j n localPrefix smaller size G hc t
        let tr : Fin (j+3) ↪ Fin n := ⟨fun i => t i.rev, fun _ _ h => Fin.rev_injective (t.injective h)⟩
        have route (q : Fin (j+3) ↪ Fin n) (near : ∃ i : Fin 2,
          G.Adj (q ⟨i.val, by omega⟩) (q ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (q ⟨i.val, by omega⟩) c ∧ G.Adj c (q ⟨i.val+1, by omega⟩)) :
          ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn q).Sublist p.support := by
          obtain ⟨i,h⟩ := near
          apply advance j n localPrefix smaller G hc q
          by_cases hi : i = 0
          · subst i
            exact Or.inl h
          · have hi' : i = 1 := by
              apply Fin.ext
              have hlt := i.isLt
              have hne : i.val ≠ 0 := fun he => hi (Fin.ext he)
              omega
            subst i
            exact Or.inr h
        by_cases front : ∃ i : Fin 2,
          G.Adj (t ⟨i.val, by omega⟩) (t ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (t ⟨i.val, by omega⟩) c ∧ G.Adj c (t ⟨i.val+1, by omega⟩)
        · exact route t front
        by_cases back : ∃ i : Fin 2,
          G.Adj (tr ⟨i.val, by omega⟩) (tr ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (tr ⟨i.val, by omega⟩) c ∧ G.Adj c (tr ⟨i.val+1, by omega⟩)
        · obtain ⟨a,b,p,ht,hs⟩ := route tr back
          refine ⟨b,a,p.reverse,ht.reverse p,?_⟩
          have hrev : List.ofFn (fun i => tr i) = (List.ofFn (fun i => t i)).reverse :=
            ofFn_rev (fun i => t i)
          rw [hrev] at hs
          rw [Walk.support_reverse]
          simpa using hs.reverse
        exact remaining (j+2) n (by omega) (by omega) (by omega) G hc higher t
          (fun i h => front ⟨i,h⟩) (fun i h => back ⟨i,h⟩)

end OMA.R_mo_26890_R1
