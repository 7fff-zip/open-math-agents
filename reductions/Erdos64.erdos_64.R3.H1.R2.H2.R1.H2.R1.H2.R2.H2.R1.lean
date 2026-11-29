import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# Removing two antipodal vertices in the balanced hexagon case of Erdős 64

Delete opposite vertices u and v from the marked hexagon and write K for the
remaining graph. Its two color classes have 31 vertices each. A cycle using
both deleted vertices is exactly two vertex-disjoint paths from neighbors of
u to neighbors of v in K. Their lengths sum to the cycle length minus four.
The other possibilities for a 32-cycle are a 32-cycle in K or one 30-edge
path between neighbors of the same deleted vertex.

The two canonical hexagon arcs leave two disjoint cross edges in K. A
27-edge cross path missing any cross edge forces a 32-cycle, even if the
path visits other hexagon vertices. If two cross edges lie in different
components, every 27-edge cross path works. Without a square, all cross
edges form a matching.

A spanning pair in K consists of two odd paths and yields a perfect matching.
For two parts of size k, Hall's criterion needs only sets of at most ceil(k/2)
on both sides. For 31 per side the threshold 16 is sharp for general
bipartite graphs: the disjoint union of K(16,15) and K(15,16) has minimum
degree 15, but the 16 vertices in its first large part have only 15 neighbors.
Thus if a monochromatic set of at most 16 vertices has too
few neighbors in K, only the 32-cycle alternative remains. Otherwise the
spanning alternative is tested by two disjoint paths of total length 60.
The residuals together are equivalent to the parent step. Existence of a
witness in every remaining graph is open.

For a separation-five chord of a 32-cycle, the hexagon can have marked
antipodes without any exterior terminal walk. The 27-edge test still works.

If the 64-cycle exists and a deletion component has m vertices while a
cross edge lies in a different component, a cycle of length m+4 is forced.
Orders 4 and 12 would give a forbidden 8- or 16-cycle. Order 28 already
gives the requested 32-cycle. This component-order lemma is valid for
Hamiltonian graphs of arbitrary order without bipartiteness.

The matching criterion uses Hall's theorem as formalized in Mathlib.
For background on the ambient conjecture see Ducoffe and Dumitru,
arXiv:2609.28594. The auxiliary graph here has a degree-two vertex.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

namespace TwoTerminals
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

/-- Delete the end edges of a path between distinct nonadjacent terminals.
The support identity records every remaining vertex, including the one-vertex path. -/
private theorem trimEnds (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    (p : G.Walk u v) (hp : p.IsPath) :
    ∃ (a b : S) (r : (G.induce S).Walk a b), G.Adj u a.val ∧ G.Adj b.val v ∧
      r.IsPath ∧ p.length = r.length + 2 ∧
      p.support = u :: (r.support.map Subtype.val ++ [v]) := by
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ x _ ux q =>
    have live : ¬ q.Nil := fun h => nonedge (h.eq ▸ ux)
    obtain ⟨path, start⟩ := (Walk.cons_isPath_iff ..).mp hp
    have last := q.adj_penultimate live
    let t := q.dropLast
    have eq : t.concat last = q := Walk.concat_dropLast last
    obtain ⟨ht, fin⟩ := (Walk.concat_isPath_iff last).mp (eq ▸ path)
    have mem (z : V) (hz : z ∈ t.support) : z ∈ S := by
      apply inside z
      · rintro rfl
        exact start (eq ▸ t.support_subset_support_concat last hz)
      · rintro rfl
        exact fin hz
    let r := t.induce S mem
    let inc := (Embedding.induce (G := G) S).toHom
    have lift : r.map inc = t := t.map_induce mem
    have supp : r.support.map Subtype.val = t.support :=
      (r.support_map inc).symm.trans (congrArg Walk.support lift)
    have len : r.length = t.length := (r.length_map inc).symm.trans (congrArg Walk.length lift)
    have hr : (r.map inc).IsPath := by rw [lift]; exact ht
    refine ⟨_, _, r, ux, last, hr.of_map, ?_, ?_⟩
    · have z := congrArg Walk.length eq
      simp only [Walk.length_concat] at z
      simp only [Walk.length_cons]; omega
    · rw [Walk.support_cons, supp]
      exact congrArg (List.cons _) (q.support_dropLast_concat live).symm

/-- Restore both terminal edges of a path in the deleted graph. -/
private theorem putEnds (ne : u ≠ v) (outU : u ∉ S) (outV : v ∉ S)
    {a b : S} (ua : G.Adj u a.val) (bv : G.Adj b.val v)
    (r : (G.induce S).Walk a b) (hr : r.IsPath) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = r.length + 2 ∧
      p.support = u :: (r.support.map Subtype.val ++ [v]) := by
  let inc := (Embedding.induce (G := G) S).toHom
  let t : G.Walk a.val b.val := r.map inc
  have path : t.IsPath := (Walk.isPath_map_iff_of_injective (Embedding.induce (G := G) S).injective).mpr hr
  have supp : t.support = r.support.map Subtype.val := r.support_map inc
  have contained {x} (hx : x ∈ t.support) : x ∈ S := by
    rw [supp] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact z.property
  have hu : u ∉ t.support := fun h => outU (contained h)
  have hv : v ∉ t.support := fun h => outV (contained h)
  refine ⟨.cons ua (t.concat bv), (path.concat hv bv).cons (by simp [hu,ne]), ?_, ?_⟩
  · rw [Walk.length_cons, Walk.length_concat, show t.length = r.length from r.length_map inc]
  · rw [Walk.support_cons, Walk.support_concat, supp]

private theorem tailReversedFrame (a b : V) (xs : List V) :
    (a :: (xs ++ [b])).reverse.tail = xs.reverse ++ [a] := by
  simp [List.reverse_cons, List.reverse_append]

/-- A simple cycle of length n through two prescribed distinct nonadjacent
vertices is exactly a pair of vertex-disjoint paths of total length n-4
between their neighbor sets in the two-vertex deletion. -/
theorem cycleThroughPairIff (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S) (n : ℕ) :
    (∃ w : G.Walk u u, w.IsCycle ∧ v ∈ w.support ∧ w.length = n) ↔
    ∃ (a b d e : S) (p : (G.induce S).Walk a b) (q : (G.induce S).Walk d e),
      G.Adj u a.val ∧ G.Adj b.val v ∧ G.Adj u d.val ∧ G.Adj e.val v ∧
      p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n := by
  classical
  constructor
  · rintro ⟨w, hw, visits, wl⟩
    let l := w.takeUntil v visits
    let r := w.dropUntil v visits
    have parts : l.append r = w := w.take_spec visits
    have cyc : (l.append r).IsCycle := parts ▸ hw
    have hl := hw.isPath_takeUntil visits
    have hr := cyc.isPath_of_append_right (Walk.not_nil_of_ne ne)
    obtain ⟨a,b,p,ua,bv,hp,lp,sp⟩ := trimEnds ne nonedge inside l hl
    obtain ⟨d,e,q,ud,ev,hq,lq,sq⟩ := trimEnds ne nonedge inside r.reverse hr.reverse
    have tails := cyc.support_nodup
    rw [Walk.tail_support_append, List.nodup_append'] at tails
    have rev : r.support = (r.reverse.support).reverse := by simp [Walk.support_reverse]
    refine ⟨a,b,d,e,p,q,ua,bv,ud,ev,hp,hq,?_,?_⟩
    · intro z hz hz'
      have separated : l.support.tail.Disjoint r.support.tail := tails.2.2
      apply separated (a := z.val)
      · rw [sp]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
      · rw [rev,sq,tailReversedFrame]
        exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨z,hz',rfl⟩))
    · have total := (l.length_append r).symm.trans (congrArg Walk.length parts)
      rw [Walk.length_reverse] at lq
      omega
  · rintro ⟨a,b,d,e,p,q,ua,bv,ud,ev,hp,hq,dis,total⟩
    obtain ⟨l,hl,ll,sl⟩ := putEnds ne outU outV ua bv p hp
    obtain ⟨r,hr,lr,sr⟩ := putEnds ne outU outV ud ev q hq
    have sep : l.support.tail.Disjoint r.reverse.support.tail := by
      intro z h1 h2
      rw [sl] at h1
      rw [Walk.support_reverse,sr,tailReversedFrame] at h2
      simp only [List.tail_cons, List.mem_append, List.mem_singleton] at h1
      simp only [List.mem_append,List.mem_reverse,List.mem_singleton] at h2
      rcases h1 with h | rfl
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        rcases h2 with h | h
        · obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
          exact dis hi (Subtype.ext eq ▸ hj)
        · exact outU (h ▸ i.property)
      · rcases h2 with h | h
        · obtain ⟨j,_,eq⟩ := List.mem_map.mp h
          exact outV (eq ▸ j.property)
        · exact ne h.symm
    refine ⟨l.append r.reverse, hl.isCycle_append hr.reverse sep (by rw [Walk.length_reverse]; omega),
      (Walk.mem_support_append_iff ..).mpr (.inl l.end_mem_support), ?_⟩
    rw [Walk.length_append,Walk.length_reverse]; omega

end TwoTerminals

namespace TwoTerminals
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

/-- Cut a cycle at its only marked vertex and retain its remaining path
in the specified induced subgraph. -/
private theorem oneMarkedIff (u : V) (out : u ∉ S) {n : ℕ} (enough : 2 < n) :
    (∃ w : G.Walk u u, w.IsCycle ∧ w.length = n ∧
      ∀ z ∈ w.support, z ≠ u → z ∈ S) ↔
    ∃ (a b : S) (p : (G.induce S).Walk a b),
      G.Adj u a.val ∧ G.Adj b.val u ∧ p.IsPath ∧ p.length + 2 = n := by
  constructor
  · rintro ⟨w, hw, len, inside⟩
    cases w with
    | nil => simp at hw
    | @cons _ x _ ux q =>
      have hq := ((Walk.cons_isCycle_iff ..).mp hw).1
      have live : ¬q.Nil := fun h => ux.ne h.eq.symm
      have bu := q.adj_penultimate live
      let t := q.dropLast
      have eq : t.concat bu = q := Walk.concat_dropLast bu
      obtain ⟨hp,away⟩ := (Walk.concat_isPath_iff bu).mp (eq ▸ hq)
      have mem (z : V) (hz : z ∈ t.support) : z ∈ S := by
        apply inside z (List.mem_cons_of_mem _ (eq ▸ t.support_subset_support_concat bu hz))
        exact fun e => away (e ▸ hz)
      let p := t.induce S mem
      let inc := (Embedding.induce (G := G) S).toHom
      have same : p.map inc = t := t.map_induce mem
      have path : (p.map inc).IsPath := by rw [same]; exact hp
      have lp : p.length = t.length := (p.length_map inc).symm.trans (congrArg Walk.length same)
      have lq : t.length+1 = q.length := by simpa only [Walk.length_concat] using congrArg Walk.length eq
      simp only [Walk.length_cons] at len
      exact ⟨_,_,p,ux,bu,path.of_map,by omega⟩
  · rintro ⟨a,b,p,ua,bu,hp,len⟩
    let inc := (Embedding.induce (G := G) S).toHom
    let q : G.Walk a.val b.val := p.map inc
    have path : q.IsPath := (Walk.isPath_map_iff_of_injective (Embedding.induce (G := G) S).injective).mpr hp
    have supp : q.support = p.support.map Subtype.val := p.support_map inc
    have mem {z : V} (hz : z ∈ q.support) : z ∈ S := by
      rw [supp] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact w.property
    let w := Walk.cons ua (q.concat bu)
    have wl : w.length = n := by
      change (Walk.cons ua (q.concat bu)).length = n
      rw [Walk.length_cons,Walk.length_concat,show q.length = p.length from p.length_map inc]
      omega
    refine ⟨w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,wl,?_⟩
    · change (Walk.cons ua (q.concat bu)).tail.IsPath
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy ..).mpr (path.concat (fun m => out (mem m)) bu)
    · intro z hz zu
      change z ∈ (Walk.cons ua (q.concat bu)).support at hz
      rw [Walk.support_cons, Walk.support_concat] at hz
      exact mem (by simpa [zu] using hz)

/-- Complete cycle-length test after deleting two nonadjacent vertices.
The three alternatives visit zero, one, or both deleted vertices. -/
theorem cyclesAfterDeletion (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {n : ℕ} (enough : 2 < n) :
    cycleGraph n ⊑ G ↔ cycleGraph n ⊑ G.induce S ∨
      (∃ (t : V) (a b : S) (p : (G.induce S).Walk a b),
        (t = u ∨ t = v) ∧ G.Adj t a.val ∧ G.Adj b.val t ∧ p.IsPath ∧ p.length + 2 = n) ∨
      ∃ (a b d e : S) (p : (G.induce S).Walk a b) (q : (G.induce S).Walk d e),
        G.Adj u a.val ∧ G.Adj b.val v ∧ G.Adj u d.val ∧ G.Adj e.val v ∧
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n := by
  classical
  have pair := cycleThroughPairIff ne nonedge outU outV inside n
  let inc := (Embedding.induce (G := G) S).toHom
  constructor
  · intro existsCycle
    obtain ⟨b,w,hw,len⟩ := (cycleGraph_isContained_iff enough).mp existsCycle
    by_cases hu : u ∈ w.support
    · by_cases hv : v ∈ w.support
      · exact .inr (.inr (pair.mp ⟨w.rotate u hu,hw.rotate hu,(w.mem_support_rotate_iff u hu).mpr hv,
          (w.length_rotate u hu).trans len⟩))
      · obtain ⟨a,d,p,ua,du,hp,lp⟩ := (oneMarkedIff u outU enough).mp
          ⟨w.rotate u hu,hw.rotate hu,(w.length_rotate u hu).trans len,fun z hz zu =>
            inside z zu (fun e => hv (e ▸ (w.mem_support_rotate_iff u hu).mp hz))⟩
        exact .inr (.inl ⟨u,a,d,p,.inl rfl,ua,du,hp,lp⟩)
    · by_cases hv : v ∈ w.support
      · obtain ⟨a,d,p,va,dv,hp,lp⟩ := (oneMarkedIff v outV enough).mp
          ⟨w.rotate v hv,hw.rotate hv,(w.length_rotate v hv).trans len,fun z hz zv =>
            inside z (fun e => hu (e ▸ (w.mem_support_rotate_iff v hv).mp hz)) zv⟩
        exact .inr (.inl ⟨v,a,d,p,.inr rfl,va,dv,hp,lp⟩)
      · have mem (z : V) (hz : z ∈ w.support) : z ∈ S :=
          inside z (fun e => hu (e ▸ hz)) (fun e => hv (e ▸ hz))
        let q := w.induce S mem
        have lift : q.map inc = w := w.map_induce mem
        have hc : (q.map inc).IsCycle := by rw [lift]; exact hw
        have ql := (q.length_map inc).symm.trans (congrArg Walk.length lift)
        exact .inl ((cycleGraph_isContained_iff enough).mpr ⟨_,q,hc.of_map,ql.trans len⟩)
  · rintro (away | one | two)
    · obtain ⟨f⟩ := away
      exact ⟨(Embedding.induce (G := G) S).toCopy.comp f⟩
    · obtain ⟨t,a,b,p,ht,ta,bt,hp,lp⟩ := one
      have ot : t ∉ S := ht.elim (fun h => h ▸ outU) (fun h => h ▸ outV)
      obtain ⟨w,hw,lw,_⟩ := (oneMarkedIff t ot enough).mpr ⟨a,b,p,ta,bt,hp,lp⟩
      exact (cycleGraph_isContained_iff enough).mpr ⟨t,w,hw,lw⟩
    · obtain ⟨w,hw,_,lw⟩ := pair.mpr two
      exact (cycleGraph_isContained_iff enough).mpr ⟨u,w,hw,lw⟩

end TwoTerminals

namespace TwoTerminals
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Pair consecutive vertices in an even list with no repeated vertex. -/
private theorem pairAlongList :
    ∀ (l : List V), l.Nodup → l.IsChain G.Adj → Even l.length →
      ∃ mate : V → V, ∀ x ∈ l, mate x ∈ l ∧ G.Adj x (mate x) ∧ mate (mate x) = x
  | [], _, _, _ => ⟨id,by simp⟩
  | [a], _, _, ev => by simp at ev
  | a :: b :: l, distinct, chain, ev => by
    classical
    obtain ⟨ha, hb, nd⟩ := (show a ∉ b :: l ∧ b ∉ l ∧ l.Nodup by simpa only [List.nodup_cons] using distinct)
    have ab := (List.isChain_cons_cons.mp chain).1
    obtain ⟨m,hm⟩ := pairAlongList l nd chain.tail.tail (by simpa only [List.length_cons,Nat.even_add_one,not_not] using ev)
    let f (x : V) := if x = a then b else if x = b then a else m x
    have abne := ab.ne
    refine ⟨f,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa [f,abne.symm] using ab
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa [f,abne.symm] using ab.symm
    obtain ⟨mx,adj,back⟩ := hm x hx
    have na : a ∉ l := fun h => ha (List.mem_cons_of_mem _ h)
    have xa : x ≠ a := fun eq => na (eq ▸ hx)
    have xb : x ≠ b := fun eq => hb (eq ▸ hx)
    have ma : m x ≠ a := fun eq => na (eq ▸ mx)
    have mb : m x ≠ b := fun eq => hb (eq ▸ mx)
    exact ⟨by simp [f,xa,xb,mx],by simpa [f,xa,xb] using adj,by simpa [f,xa,xb,ma,mb] using back⟩

/-- A disjoint pair uses all vertices when its two support sizes add to the order. -/
theorem coverByTwoPaths [Fintype V] {a b d e : V} (p : G.Walk a b) (q : G.Walk d e)
    (hp : p.IsPath) (hq : q.IsPath) (sep : p.support.Disjoint q.support)
    (full : p.length + q.length + 2 = Fintype.card V) :
    ∀ x, x ∈ p.support ∨ x ∈ q.support := by
  classical
  have nd : (p.support ++ q.support).Nodup := List.nodup_append'.mpr ⟨hp.support_nodup,hq.support_nodup,sep⟩
  have size : (p.support ++ q.support).toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup nd, List.length_append, p.length_support, q.length_support]
    omega
  have cover : (p.support ++ q.support).toFinset = Finset.univ := Finset.eq_univ_of_card _ size
  intro x
  have hx : x ∈ (p.support ++ q.support).toFinset := cover ▸ Finset.mem_univ x
  simpa using hx

/-- Two disjoint odd paths covering the vertices give a perfect matching
by pairing consecutive vertices on each path. -/
theorem perfectMatchingOfTwoPaths [Fintype V] {a b d e : V} (p : G.Walk a b) (q : G.Walk d e)
    (hp : p.IsPath) (hq : q.IsPath) (sep : p.support.Disjoint q.support)
    (ep : Even p.support.length) (eq : Even q.support.length)
    (full : p.length + q.length + 2 = Fintype.card V) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have inOne := coverByTwoPaths p q hp hq sep full
  obtain ⟨l,hl⟩ := pairAlongList p.support hp.support_nodup p.isChain_adj_support ep
  obtain ⟨r,hr⟩ := pairAlongList q.support hq.support_nodup q.isChain_adj_support eq
  let mate (x : V) := if x ∈ p.support then l x else r x
  have pair (x : V) : G.Adj x (mate x) ∧ mate (mate x) = x := by
    by_cases h : x ∈ p.support
    · obtain ⟨lm,la,lb⟩ := hl x h
      simpa [mate,h,lm] using And.intro la lb
    · obtain ⟨rm,ra,rb⟩ := hr x ((inOne x).resolve_left h)
      have rn : r x ∉ p.support := fun m => sep m rm
      simpa [mate,h,rn] using And.intro ra rb
  let M : G.Subgraph := {
    verts := Set.univ
    Adj := fun x y => mate x = y
    adj_sub := fun {x _} h => h ▸ (pair x).1
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun x _ h => h ▸ (pair x).2⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr (fun x => ⟨mate x,rfl,?_⟩)⟩
  intro y hy
  change mate x = y at hy
  exact hy.symm

end TwoTerminals

namespace TwoTerminals
open Finset
open scoped Classical

/-- The complement of two distinct marked vertices has exactly two fewer
vertices, independently of how the induced set is presented. -/
theorem cardAfterRemovingTwo {V : Type*} [Fintype V] {S : Set V} [Fintype S] {u v : V}
    (ne : u ≠ v) (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S) :
    Fintype.card S + 2 = Fintype.card V := by
  classical
  have comp : S.toFinsetᶜ = {u,v} := by
    ext z
    simp only [mem_compl,Set.mem_toFinset,mem_insert,mem_singleton]
    exact ⟨fun h => by by_contra! neither; exact h (inside z neither.1 neither.2),
      fun h => h.elim (fun e => e ▸ outU) (fun e => e ▸ outV)⟩
  have total := card_compl_add_card S.toFinset
  rw [comp,card_pair ne,Set.toFinset_card] at total
  omega

end TwoTerminals

namespace TwoTerminals
open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.HexagonNeighborhood (commonUnique)
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

/-- If an order-n cycle exists, the two terminal paths cover the remaining
vertices. The two terminals may have arbitrary degrees. -/
theorem spanningPairIff [Fintype V] (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {n : ℕ} (enough : 2 < n) (order : Fintype.card V = n) :
    cycleGraph n ⊑ G ↔
    ∃ (a b d e : S) (p : (G.induce S).Walk a b) (q : (G.induce S).Walk d e),
      G.Adj u a.val ∧ G.Adj b.val v ∧ G.Adj u d.val ∧ G.Adj e.val v ∧
      p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n := by
  classical
  rw [← cycleThroughPairIff ne nonedge outU outV inside n]
  constructor
  · intro copy
    obtain ⟨x,w,hw,len⟩ := (cycleGraph_isContained_iff enough).mp copy
    have span := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hw,len.trans order.symm⟩
    have hu := span.mem_support u
    exact ⟨w.rotate u hu,hw.rotate hu,(w.mem_support_rotate_iff u hu).mpr (span.mem_support v),
      (w.length_rotate u hu).trans len⟩
  · rintro ⟨w,hw,_,len⟩
    exact (cycleGraph_isContained_iff enough).mpr ⟨u,w,hw,len⟩

/-- In a bipartite graph, a path joining opposite terminal-neighbor sets
has an even number of vertices when the terminals have opposite colors. -/
theorem evenSupportAcross (c : G.Coloring Bool) (different : c u ≠ c v) {a b : S}
    (ua : G.Adj u a.val) (bv : G.Adj b.val v) (p : (G.induce S).Walk a b) :
    Even p.support.length := by
  let color : (G.induce S).Coloring Bool := c.comp (Embedding.induce (G := G) S).toHom
  have diff : color a ≠ color b := (show ∀ i j x y : Bool,
    i ≠ j → i ≠ x → y ≠ j → x ≠ y by decide) _ _ _ _ different (c.valid ua) (c.valid bv)
  rw [p.length_support,Nat.even_add_one]
  exact fun ev => diff (Bool.eq_iff_iff.mpr ((color.even_length_iff_congr p).mp ev))

/-- Deleting nonadjacent vertices of opposite color from a Hamiltonian
bipartite graph leaves a graph with a perfect matching. -/
theorem matchingAfterSpanning [Fintype V] [Fintype S] (c : G.Coloring Bool)
    (different : c u ≠ c v) (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {n : ℕ} (enough : 2 < n) (order : Fintype.card V = n)
    (spanning : cycleGraph n ⊑ G) :
    ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := by
  have count := (cardAfterRemovingTwo ne outU outV inside).trans order
  obtain ⟨a,b,d,e,p,q,ua,bv,ud,ev,hp,hq,sep,len⟩ :=
    (spanningPairIff ne nonedge outU outV inside enough order).mp spanning
  exact perfectMatchingOfTwoPaths p q hp hq sep (evenSupportAcross c different ua bv p)
    (evenSupportAcross c different ud ev q) (by omega)

/-- In the absence of a square, edges between the two neighbor sets form
a matching: any two have equal left ends precisely when they have equal right ends. -/
theorem crossEdgesMatch (no4 : ¬ cycleGraph 4 ⊑ G) (outU : u ∉ S) (outV : v ∉ S)
    {a b d e : S} (ua : G.Adj u a.val) (bv : G.Adj b.val v) (ud : G.Adj u d.val)
    (ev : G.Adj e.val v) (ab : (G.induce S).Adj a b) (de : (G.induce S).Adj d e) :
    a = d ↔ b = e := by
  constructor
  · rintro rfl
    have av : a.val ≠ v := fun h => outV (h ▸ a.property)
    exact Subtype.ext (commonUnique no4 av
      (show G.Adj a.val b.val from ab) bv.symm (show G.Adj a.val e.val from de) ev.symm)
  · rintro rfl
    have bu : b.val ≠ u := fun h => outU (h ▸ b.property)
    exact Subtype.ext (commonUnique no4 bu
      (show G.Adj a.val b.val from ab).symm ua (show G.Adj d.val b.val from de).symm ud)

/-- Without a cycle of length k+5, every length-k cross path meets every
edge between the same neighbor sets. This allows contact with the hexagon. -/
theorem meetsEveryCrossEdge (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {k : ℕ} (avoid : ¬ cycleGraph (k+5) ⊑ G) {a b d e : S}
    (p : (G.induce S).Walk a b) (hp : p.IsPath) (len : p.length = k)
    (ua : G.Adj u a.val) (bv : G.Adj b.val v) (ud : G.Adj u d.val) (ev : G.Adj e.val v)
    (de : (G.induce S).Adj d e) : d ∈ p.support ∨ e ∈ p.support := by
  by_contra! fail
  have sep : p.support.Disjoint de.toWalk.support := by
    intro z zp ze
    rcases (show z = d ∨ z = e by simpa [Adj.toWalk] using ze) with rfl | rfl
    · exact fail.1 zp
    · exact fail.2 zp
  have pair := (cycleThroughPairIff ne nonedge outU outV inside (k+5)).mpr
    ⟨a,b,d,e,p,de.toWalk,ua,bv,ud,ev,hp,Walk.IsPath.of_adj de,sep,by simp [len,Nat.add_assoc]⟩
  obtain ⟨w,hw,_,lw⟩ := pair
  exact avoid ((cycleGraph_isContained_iff (show 2 < k+5 by omega)).mpr ⟨u,w,hw,lw⟩)

/-- Cross edges in different components cannot both be hit by one path.
A length-k cross path anywhere then forces a cycle of length k+5. -/
theorem separatedCrossEdgesForceCycle (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {a b d e i j : S} (ud : G.Adj u d.val) (ev : G.Adj e.val v) (de : (G.induce S).Adj d e)
    (ui : G.Adj u i.val) (jv : G.Adj j.val v) (ij : (G.induce S).Adj i j)
    (apart : ¬ (G.induce S).Reachable d i) (p : (G.induce S).Walk a b) (hp : p.IsPath)
    (ua : G.Adj u a.val) (bv : G.Adj b.val v) : cycleGraph (p.length + 5) ⊑ G := by
  classical
  by_contra absent
  have reaches {x y : S} (xy : (G.induce S).Adj x y) (ux : G.Adj u x.val) (yv : G.Adj y.val v) :
      (G.induce S).Reachable a x := by
    rcases meetsEveryCrossEdge ne nonedge outU outV inside absent p hp rfl ua bv ux yv xy with h | h
    · exact ⟨p.takeUntil x h⟩
    · exact (p.takeUntil y h).reachable.trans xy.symm.reachable
  exact apart ((reaches de ud ev).symm.trans (reaches ij ui jv))

end TwoTerminals

namespace TwoTerminals
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

/-- A component covered by one of two disjoint spanning paths has that
path's support as soon as a vertex of the other component is prescribed. -/
private theorem componentSizeOfCover {W : Type*} [Fintype W] {K : SimpleGraph W}
    {a b d e x y : W} (p : K.Walk a b) (q : K.Walk d e) (hp : p.IsPath)
    (cover : ∀ z, z ∈ p.support ∨ z ∈ q.support) (apart : ¬ K.Reachable x y)
    (xp : x ∈ p.support) :
    ({w | K.Reachable x w} : Set _).ncard = p.length + 1 ∧ y ∉ p.support := by
  classical
  have reach {a b : W} (w : K.Walk a b) {i j : W} (hi : i ∈ w.support) (hj : j ∈ w.support) :
      K.Reachable i j := (w.takeUntil i hi).reachable.symm.trans (w.takeUntil j hj).reachable
  have yp : y ∉ p.support := fun h => apart (reach p xp h)
  have yq := (cover y).resolve_left yp
  have eq : {w | K.Reachable x w} = (↑p.support.toFinset : Set W) := by
    ext z
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset]
    constructor
    · intro xz
      exact (cover z).resolve_right (fun hz => apart (xz.trans (reach q hz yq)))
    · exact reach p xp
  exact ⟨by rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup hp.support_nodup,p.length_support],yp⟩

/-- Let a Hamiltonian graph have two nonadjacent marked vertices. If a
component of the deletion has m vertices and there is a cross edge in a
different component, the original graph contains a cycle of length m+4.
The conclusion does not require bipartiteness. -/
theorem componentOrderPlusFour [Fintype V] [Fintype S] (ne : u ≠ v) (nonedge : ¬ G.Adj u v)
    (outU : u ∉ S) (outV : v ∉ S) (inside : ∀ z, z ≠ u → z ≠ v → z ∈ S)
    {n : ℕ} (enough : 2 < n) (order : Fintype.card V = n)
    (spanning : cycleGraph n ⊑ G) (x : S) {y z : S}
    (uy : G.Adj u y.val) (zv : G.Adj z.val v) (yz : (G.induce S).Adj y z)
    (apart : ¬ (G.induce S).Reachable x y) :
    cycleGraph (({w | (G.induce S).Reachable x w} : Set S).ncard + 4) ⊑ G := by
  classical
  let K := G.induce S
  let m := ({w | K.Reachable x w} : Set _).ncard
  obtain ⟨a,b,d,e,p,q,ua,bv,ud,ev,hp,hq,sep,total⟩ :=
    (spanningPairIff ne nonedge outU outV inside enough order).mp spanning
  have count := (cardAfterRemovingTwo ne outU outV inside).trans order
  have cover := coverByTwoPaths p q hp hq sep (by omega)
  have make {i j : S} (r : K.Walk i j) (hr : r.IsPath) (ui : G.Adj u i.val) (jv : G.Adj j.val v)
      (hits : x ∈ r.support) (size : m = r.length + 1) (miss : y ∉ r.support) :
      cycleGraph (m+4) ⊑ G := by
    have nz : z ∉ r.support := fun hz => apart (((r.takeUntil x hits).reachable.symm.trans
      (r.takeUntil z hz).reachable).trans yz.symm.reachable)
    have dis : r.support.Disjoint yz.toWalk.support := by
      intro k kr ke
      rcases (show k = y ∨ k = z by simpa [Adj.toWalk] using ke) with rfl | rfl
      · exact miss kr
      · exact nz kr
    obtain ⟨w,hw,_,lw⟩ := (cycleThroughPairIff ne nonedge outU outV inside (m+4)).mpr
      ⟨i,j,y,z,r,yz.toWalk,ui,jv,uy,zv,hr,Walk.IsPath.of_adj yz,dis,by rw [size]; rfl⟩
    exact (cycleGraph_isContained_iff (show 2 < m+4 by omega)).mpr ⟨u,w,hw,lw⟩
  rcases cover x with xp | xq
  · obtain ⟨size,miss⟩ := componentSizeOfCover p q hp cover apart xp
    exact make p hp ua bv xp size miss
  · obtain ⟨size,miss⟩ := componentSizeOfCover q p hq (fun z => (cover z).symm) apart xq
    exact make q hq ud ev xq size miss

end TwoTerminals

namespace TwoTerminals
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A perfect matching injects each finite vertex set into its neighborhood. -/
theorem neighborhoodOfMatching {M : G.Subgraph} (hm : M.IsPerfectMatching) (T : Finset V) :
    T.card ≤ (T.biUnion (fun x => G.neighborFinset x)).card := by
  classical
  have unique := Subgraph.isPerfectMatching_iff.mp hm
  let mate (x : V) := (unique x).choose
  have adj (x : V) : M.Adj x (mate x) := (unique x).choose_spec.1
  apply card_le_card_of_injOn mate
  · intro x hx
    exact mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset ..).mpr (M.adj_sub (adj x))⟩
  · intro _ _ _ _ h
    exact hm.1.eq_of_adj_right (h ▸ adj _) (adj _)

/-- For two parts of size k, Hall's inequalities only need testing on sets
of size at most h in either part, whenever k ≤ 2h. If a large set is
deficient, choose k-|T|+1 vertices outside its neighborhood on the other side. -/
theorem smallHallIff (c : G.Coloring Bool) {k h : ℕ}
    (size : ∀ b : Bool, (univ.filter (fun x => c x = b)).card = k) (limit : k ≤ 2*h) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ (b : Bool) (T : Finset V), (∀ x ∈ T, c x = b) → T.card ≤ h →
        T.card ≤ (T.biUnion (fun x => G.neighborFinset x)).card := by
  classical
  constructor
  · rintro ⟨M,hm⟩ _ T _ _
    exact neighborhoodOfMatching G hm T
  intro test
  let part (b : Bool) := univ.filter (fun x => c x = b)
  let N (T : Finset V) := T.biUnion (fun x => G.neighborFinset x)
  have other {z w : V} (edge : G.Adj z w) : c w = !(c z) :=
    (show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ (c.valid edge)
  have neighbor {b : Bool} {T : Finset V} (sub : T ⊆ part b) : N T ⊆ part (!b) := by
    intro y hy
    obtain ⟨x,hx,xy⟩ := mem_biUnion.mp hy
    have cx : c x = b := (mem_filter.mp (sub hx)).2
    exact mem_filter.mpr ⟨mem_univ _,(other ((G.mem_neighborFinset ..).mp xy)).trans (congrArg Bool.not cx)⟩
  have mono (b : Bool) (T : Finset V) (sub : T ⊆ part b) : T.card ≤ (N T).card := by
    by_contra! bad
    by_cases small : T.card ≤ h
    · exact (Nat.not_le_of_gt bad) (test b T (fun x hx => (mem_filter.mp (sub hx)).2) small)
    have tn : T.card ≤ k := (card_le_card sub).trans_eq (size b)
    have opp := card_sdiff_of_subset (neighbor sub)
    rw [show (part (!b)).card = k from size (!b)] at opp
    have room : k-T.card+1 ≤ (part (!b) \ N T).card := by omega
    obtain ⟨Y,subY,yc⟩ := exists_subset_card_eq room
    have Yopp : Y ⊆ part (!b) := fun _ hy => (mem_sdiff.mp (subY hy)).1
    have NY : N Y ⊆ part b \ T := by
      intro z hz
      have zz := neighbor Yopp hz
      refine mem_sdiff.mpr ⟨by simpa using zz,?_⟩
      intro zt
      obtain ⟨y,hy,yz⟩ := mem_biUnion.mp hz
      apply (mem_sdiff.mp (subY hy)).2
      exact mem_biUnion.mpr ⟨z,zt,(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp yz).symm⟩
    have ly := test (!b) Y (fun y hy => (mem_filter.mp (Yopp hy)).2) (by omega)
    have uy := card_le_card NY
    rw [card_sdiff_of_subset sub,show (part b).card = k from size b] at uy
    change Y.card ≤ (N Y).card at ly
    omega
  have allSets (T : Finset V) : T.card ≤ (N T).card := by
    let A := T.filter (fun x => c x = true)
    let B := T.filter (fun x => c x = false)
    have ab : A ∪ B = T := by ext x; cases h : c x <;> simp [A,B,h]
    have Aleft : A ⊆ part true := fun x hx => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
    have Bright : B ⊆ part false := fun x hx => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
    have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
      Bool.noConfusion ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
    have nd : Disjoint (N A) (N B) := Finset.disjoint_left.mpr (fun _ ha hb =>
      Bool.noConfusion ((mem_filter.mp (neighbor Aleft ha)).2.symm.trans (mem_filter.mp (neighbor Bright hb)).2))
    have l := mono true A Aleft
    have r := mono false B Bright
    have eq : N A ∪ N B = N T := by rw [← ab]; exact Finset.union_biUnion.symm
    have ct := card_union_of_disjoint dis
    have cn := card_union_of_disjoint nd
    rw [ab] at ct
    rw [eq] at cn
    omega
  have bip : G.IsBipartiteWith {v | c v = true} {v | c v = false} := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ ha hb => Bool.noConfusion (ha.symm.trans hb))
    · intro x y xy
      have opp := other xy
      cases hx : c x <;> simp_all
  apply exists_isPerfectMatching_of_forall_ncard_le bip
  intro s
  have ns : (↑(N s.toFinset) : Set V) = ⋃ x ∈ s, G.neighborSet x := by
    ext y
    simp [N,mem_neighborSet]
  rw [← ns,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card']
  exact allSets _

/-- A version with set cardinalities makes the neighborhood independent
of the decidable-equality implementation on an induced vertex type. -/
theorem smallHallSets (c : G.Coloring Bool) {k h : ℕ}
    (size : ∀ b : Bool, (univ.filter (fun x => c x = b)).card = k) (limit : k ≤ 2*h) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ (b : Bool) (T : Finset V), (∀ x ∈ T, c x = b) → T.card ≤ h →
        T.card ≤ (⋃ x ∈ (T : Set V), G.neighborSet x).ncard := by
  classical
  have count (T : Finset V) : (⋃ x ∈ (T : Set V), G.neighborSet x).ncard =
      (T.biUnion (fun x => G.neighborFinset x)).card := by
    have eq : (⋃ x ∈ (T : Set V), G.neighborSet x) =
        (↑(T.biUnion (fun x => G.neighborFinset x)) : Set V) := by
      ext y
      simp [mem_neighborSet]
    rw [eq,Set.ncard_coe_finset]
  simp_rw [count]
  exact smallHallIff G c size limit

end TwoTerminals

namespace TwoTerminals
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- A Boolean partition with k vertices on either side has order 2k. -/
theorem cardOfEqualParts [Fintype V] (c : G.Coloring Bool) {k : ℕ}
    (sizes : ∀ b : Bool, (univ.filter (fun z => c z = b)).card = k) : Fintype.card V = 2*k := by
  classical
  let A := univ.filter (fun z => c z = true)
  have comp : Aᶜ = univ.filter (fun z => c z = false) := by ext x; cases h : c x <;> simp [A,h]
  have count := card_compl_add_card A
  rw [comp,sizes false,show A.card = k from sizes true] at count
  omega

/-- Removing opposite colors from equal parts leaves equal parts, each
smaller by one. -/
theorem equalPartsAfterDeletion [Fintype V] (c : G.Coloring Bool) {u v : V} (co : c u ≠ c v) {k : ℕ}
    (sizes : ∀ b : Bool, (univ.filter (fun z => c z = b)).card = k+1) (b : Bool) :
    (univ.filter (fun z : {x : V // x ≠ u ∧ x ≠ v} => c z.val = b)).card = k := by
  classical
  let T := univ.filter (fun z => c z = b)
  have bij : (univ.filter (fun z : {x : V // x ≠ u ∧ x ≠ v} => c z.val = b)).card =
      ((T.erase u).erase v).card := by
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      exact mem_erase.mpr ⟨z.property.2,mem_erase.mpr ⟨z.property.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩⟩⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro z hz
      obtain ⟨zv,h⟩ := mem_erase.mp hz
      obtain ⟨zu,zt⟩ := mem_erase.mp h
      exact ⟨⟨z,zu,zv⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp zt).2⟩,rfl⟩
  rw [bij]
  have tsize : T.card = k+1 := sizes b
  by_cases cu : c u = b
  · have cv : c v ≠ b := fun e => co (cu.trans e.symm)
    have yes : u ∈ T := by simp [T,cu]
    have no : v ∉ T.erase u := by simp [T,cv]
    rw [erase_eq_of_notMem no, card_erase_of_mem yes,tsize]
    omega
  · have cv : c v = b := (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ co cu
    have yes : v ∈ T := by simp [T,cv]
    have no : u ∉ T := by simp [T,cu]
    rw [erase_eq_of_notMem no, card_erase_of_mem yes,tsize]
    omega

/-- The two original three-edge arcs give vertex-disjoint cross edges in
the deletion of antipodes, even if the hexagon has additional neighbors. -/
theorem frameEdges (f : cycleGraph 6 ↪g G) :
    let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
    ∃ a b d e : S, G.Adj (f 0) a.val ∧ (G.induce S).Adj a b ∧ G.Adj b.val (f 3) ∧
      G.Adj (f 0) d.val ∧ (G.induce S).Adj d e ∧ G.Adj e.val (f 3) ∧
      [a,b].Disjoint [d,e] := by
  let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
  let lift (i : Fin 6) (n0 : i ≠ 0) (n3 : i ≠ 3) : S := ⟨f i,f.injective.ne n0,f.injective.ne n3⟩
  refine ⟨lift 1 (by decide) (by decide),lift 2 (by decide) (by decide),
    lift 5 (by decide) (by decide),lift 4 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 1 2)
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 2 3)
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 5)
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 5 4)
  · exact f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 4 3)
  · intro z hz hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz hy
    rcases hz with rfl | rfl <;> rcases hy with eq | eq <;>
      have bad := f.injective (congrArg Subtype.val eq) <;> revert bad <;> decide

end TwoTerminals

namespace TwoTerminals
open SimpleGraph

/-- A 32-cycle with a chord at separation five contains a hexagon whose
chosen antipodes have no exterior walk at all. The three paths between the
chord ends have lengths 1, 5 and 27. The cycles have lengths 6, 28 and 32. -/
theorem exteriorEarIsNotNecessary :
    ∃ (G : SimpleGraph (Fin 32)) (f : cycleGraph 6 ↪g G), cycleGraph 32 ⊑ G ∧
      ∀ p : G.Walk (f 0) (f 3),
        ¬ (∀ z ∈ p.support, z ∈ Set.range f → z = f 0 ∨ z = f 3) := by
  let G := cycleGraph 32 ⊔ edge (0 : Fin 32) 5
  let lab (i : Fin 6) : Fin 32 := ⟨(i+1).val,by have := (i+1).isLt; omega⟩
  have inj : ∀ a b, lab a = lab b → a = b := by decide
  have eq : ∀ i j, G.Adj (lab i) (lab j) ↔ (cycleGraph 6).Adj i j := by
    dsimp only [G,lab]
    simp only [sup_adj,edge_adj]
    decide
  let f : cycleGraph 6 ↪g G := ⟨⟨lab,@inj⟩,eq _ _⟩
  have neighbors : ∀ y : Fin 32, G.Adj (lab 0) y → y = lab 1 ∨ y = lab 5 := by
    dsimp only [G,lab]
    simp only [sup_adj,edge_adj]
    decide
  refine ⟨G,f,⟨Copy.ofLE _ _ le_sup_left⟩,?_⟩
  intro p exterior
  have live := Walk.not_nil_of_ne (f.injective.ne (by decide : (0 : Fin 6) ≠ 3)) (p := p)
  have hs : p.snd ∈ p.support := p.getVert_mem_support 1
  rcases neighbors p.snd (p.adj_snd live) with h | h
  · have e := exterior p.snd hs ⟨1,h.symm⟩
    rcases e with e | e <;> have impossible := f.injective (h.symm.trans e) <;> revert impossible <;> decide
  · have e := exterior p.snd hs ⟨5,h.symm⟩
    rcases e with e | e <;> have impossible := f.injective (h.symm.trans e) <;> revert impossible <;> decide

end TwoTerminals

namespace TwoTerminals
open SimpleGraph Finset
open scoped Classical

/-- The two color classes are determined by their sizes relative to one color. -/
theorem sizesOfRelative {V : Type*} [Fintype V] {G : SimpleGraph V} (c : G.Coloring Bool)
    (b : Bool) {k : ℕ} (same : (univ.filter (fun x => c x = b)).card = k)
    (diff : (univ.filter (fun x => c x ≠ b)).card = k) (a : Bool) :
    (univ.filter (fun x => c x = a)).card = k := by
  by_cases eq : a = b
  · simpa only [eq] using same
  · have e : univ.filter (fun x => c x = a) = univ.filter (fun x => c x ≠ b) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact (show ∀ i j z : Bool, i ≠ j → (z = i ↔ z ≠ j) by decide) a b (c x) eq
    rwa [e]

/-- The exact matching split makes no degree or connectivity
assumption. Those hypotheses enter only in the two open residuals. -/
theorem balancedHexagonTest {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J)
    (sizes : ∀ b : Bool, (univ.filter (fun x => c x = b)).card = 32)
    (no8 : ¬ cycleGraph 8 ⊑ J) (no16 : ¬ cycleGraph 16 ⊑ J) :
    let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
    let K := J.induce S
    let pair := fun n : ℕ =>
      ∃ (a b d e : S) (p : K.Walk a b) (q : K.Walk d e),
        J.Adj (f 0) a.val ∧ J.Adj b.val (f 3) ∧ J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n
    let short := cycleGraph 32 ⊑ K ∨
      (∃ (z : V) (a b : S) (p : K.Walk a b), (z = f 0 ∨ z = f 3) ∧
        J.Adj z a.val ∧ J.Adj b.val z ∧ p.IsPath ∧ p.length + 2 = 32) ∨ pair 32
    let blocked := ∀ (a b d e : S) (p : K.Walk a b), p.IsPath → p.length = 27 →
      J.Adj (f 0) a.val → J.Adj b.val (f 3) → J.Adj (f 0) d.val → J.Adj e.val (f 3) →
      K.Adj d e → d ∈ p.support ∨ e ∈ p.support
    let deficient := ∃ (b : Bool) (T : Finset S), (∀ x ∈ T, c x.val = b) ∧ T.card ≤ 16 ∧
      (⋃ x ∈ (T : Set S), K.neighborSet x).ncard < T.card
    let exceptional := ∃ x d e : S, J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧ K.Adj d e ∧
      ¬K.Reachable x d ∧
      (let m := ({w | K.Reachable x w} : Set S).ncard
       m = 4 ∨ m = 12 ∨ m = 28)
    (cycleGraph 32 ⊑ J ∨ cycleGraph 64 ⊑ J) ↔
      (blocked → (deficient ∨ exceptional) → short) ∧ (blocked → (∃ M : K.Subgraph, M.IsPerfectMatching) → ¬exceptional → short ∨ pair 64) := by
  classical
  dsimp only
  let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
  let K := J.induce S
  have ne : f 0 ≠ f 3 := f.injective.ne (by decide)
  have nonedge : ¬ J.Adj (f 0) (f 3) := fun e => (by decide : ¬(cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have ou : f 0 ∉ S := fun h => h.1 rfl
  have ov : f 3 ∉ S := fun h => h.2 rfl
  have allOther (x : V) (a : x ≠ f 0) (b : x ≠ f 3) : x ∈ S := ⟨a,b⟩
  have co : c (f 0) ≠ c (f 3) := (show ∀ a b d e : Bool, a ≠ b → b ≠ d → d ≠ e → a ≠ e by decide)
    _ _ _ _ (c.valid (f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)))
      (c.valid (f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 1 2)))
      (c.valid (f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 2 3)))
  let ck : K.Coloring Bool := c.comp (Embedding.induce (G := J) S).toHom
  have ksizes (b : Bool) : (univ.filter (fun x => ck x = b)).card = 31 :=
    equalPartsAfterDeletion c co (k := 31) sizes b
  have order : Fintype.card V = 64 := cardOfEqualParts c sizes
  have c32 := cyclesAfterDeletion ne nonedge ou ov allOther (by decide : 2 < 32)
  have c64 := spanningPairIff ne nonedge ou ov allOther (by decide : 2 < 64) order
  have hall := smallHallSets K ck ksizes (by decide : 31 ≤ 2*16)
  constructor
  · intro existsCycle
    constructor
    · intro _ deficient
      rcases existsCycle with short | spanning
      · exact c32.mp short
      · rcases deficient with badSet | badComponent
        · obtain ⟨col,T,mono,cap,fails⟩ := badSet
          have pm := matchingAfterSpanning c co ne nonedge ou ov allOther (by decide : 2 < 64)
            order spanning
          exact (Nat.not_le_of_gt fails (hall.mp pm col T mono cap)).elim
        · obtain ⟨x,d,e,ud,ev,de,apart,size⟩ := badComponent
          have forced := componentOrderPlusFour ne nonedge ou ov allOther (by decide : 2 < 64)
            order spanning x ud ev de apart
          rcases size with four | twelve | twentyEight
          · rw [four] at forced
            exact (no8 forced).elim
          · rw [twelve] at forced
            exact (no16 forced).elim
          · rw [twentyEight] at forced
            exact c32.mp forced
    · intro _ _ _
      exact existsCycle.elim (fun h => .inl (c32.mp h)) (fun h => .inr (c64.mp h))
  · rintro ⟨deficient,matched⟩
    by_cases has : cycleGraph 32 ⊑ J
    · exact .inl has
    have hits (a b d e : S) (p : K.Walk a b) (hp : p.IsPath) (len : p.length = 27)
        (ua : J.Adj (f 0) a.val) (bv : J.Adj b.val (f 3)) (ud : J.Adj (f 0) d.val)
        (ev : J.Adj e.val (f 3)) (de : K.Adj d e) : d ∈ p.support ∨ e ∈ p.support :=
      meetsEveryCrossEdge ne nonedge ou ov allOther (k := 27) has p hp len ua bv ud ev de
    by_cases pm : ∃ M : K.Subgraph, M.IsPerfectMatching
    · by_cases exceptional : ∃ x d e : S, J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧ K.Adj d e ∧
          ¬K.Reachable x d ∧
          (let m := ({w | K.Reachable x w} : Set S).ncard
           m = 4 ∨ m = 12 ∨ m = 28)
      · exact .inl (c32.mpr (deficient hits (.inr exceptional)))
      · exact (matched hits pm exceptional).elim (fun h => .inl (c32.mpr h)) (fun h => .inr (c64.mpr h))
    · have fails := mt hall.mpr pm
      push Not at fails
      obtain ⟨b,T,monochrome,cap,witness⟩ := fails
      exact .inl (c32.mpr (deficient hits (.inl ⟨b,T,monochrome,cap,witness⟩)))

end TwoTerminals

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

/-- A small Hall obstruction or an exceptional component leaves only a 32-cycle.
Find one of the three 32-cycle certificates in the deleted graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
    (J.induce {x | x ≠ s}).Connected → c s = c t →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
    let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
    let K := J.induce S
    let pair := fun n : ℕ =>
      ∃ (a b d e : S) (p : K.Walk a b) (q : K.Walk d e),
        J.Adj (f 0) a.val ∧ J.Adj b.val (f 3) ∧ J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n
    let short := cycleGraph 32 ⊑ K ∨
      (∃ (z : V) (a b : S) (p : K.Walk a b), (z = f 0 ∨ z = f 3) ∧
        J.Adj z a.val ∧ J.Adj b.val z ∧ p.IsPath ∧ p.length + 2 = 32) ∨ pair 32
    let blocked := ∀ (a b d e : S) (p : K.Walk a b), p.IsPath → p.length = 27 →
      J.Adj (f 0) a.val → J.Adj b.val (f 3) → J.Adj (f 0) d.val → J.Adj e.val (f 3) →
      K.Adj d e → d ∈ p.support ∨ e ∈ p.support
    let deficient := ∃ (b : Bool) (T : Finset S), (∀ x ∈ T, c x.val = b) ∧ T.card ≤ 16 ∧
      (⋃ x ∈ (T : Set S), K.neighborSet x).ncard < T.card
    let exceptional := ∃ x d e : S, J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧ K.Adj d e ∧
      ¬K.Reachable x d ∧
      (let m := ({w | K.Reachable x w} : Set S).ncard
       m = 4 ∨ m = 12 ∨ m = 28)
    blocked → (deficient ∨ exceptional) → short

/-- With a perfect matching and no exceptional component, find a 32-cycle
certificate or a disjoint pair of total length 60. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
    (J.induce {x | x ≠ s}).Connected → c s = c t →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
    let S : Set V := {x | x ≠ f 0 ∧ x ≠ f 3}
    let K := J.induce S
    let pair := fun n : ℕ =>
      ∃ (a b d e : S) (p : K.Walk a b) (q : K.Walk d e),
        J.Adj (f 0) a.val ∧ J.Adj b.val (f 3) ∧ J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + 4 = n
    let short := cycleGraph 32 ⊑ K ∨
      (∃ (z : V) (a b : S) (p : K.Walk a b), (z = f 0 ∨ z = f 3) ∧
        J.Adj z a.val ∧ J.Adj b.val z ∧ p.IsPath ∧ p.length + 2 = 32) ∨ pair 32
    let blocked := ∀ (a b d e : S) (p : K.Walk a b), p.IsPath → p.length = 27 →
      J.Adj (f 0) a.val → J.Adj b.val (f 3) → J.Adj (f 0) d.val → J.Adj e.val (f 3) →
      K.Adj d e → d ∈ p.support ∨ e ∈ p.support
    let exceptional := ∃ x d e : S, J.Adj (f 0) d.val ∧ J.Adj e.val (f 3) ∧ K.Adj d e ∧
      ¬K.Reachable x d ∧
      (let m := ({w | K.Reachable x w} : Set S).ncard
       m = 4 ∨ m = 12 ∨ m = 28)
    blocked → (∃ M : K.Subgraph, M.IsPerfectMatching) → ¬exceptional → short ∨ pair 64

/-- The two smaller path-existence problems imply the balanced parent step. -/
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro deficient matched V fin J dec s t c f cap st ds dt floor conn color no4 no8 no16 healthy attach globalFold localFold nearest ears left right excess
  have sizes := TwoTerminals.sizesOfRelative c (c s) left right
  have order : Fintype.card V = 64 := TwoTerminals.cardOfEqualParts c sizes
  have atS := HexagonNeighborhood.spanningCycleIffDeletedPath (G := J) s (by decide : 0 < 62) order
  have atHex := TwoTerminals.balancedHexagonTest J c f sizes no8 no16
  have leanCase := deficient V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  have matchedCase := matched V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
  have cycle := atHex.mpr ⟨leanCase,matchedCase⟩
  exact cycle.elim Or.inl (fun h => Or.inr (atS.mp h))

/-- Neither residual adds an assumption to the original target. -/
theorem residuals_iff : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2.H2 ↔ H1 ∧ H2 := by
  classical
  constructor
  · intro old
    have solve :
      ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
        (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
        s ≠ t → J.degree s = 2 → 2 ≤ J.degree t → (∀ x, x ≠ s → x ≠ t → 3 ≤ J.degree x) →
        (J.induce {x | x ≠ s}).Connected → c s = c t →
        (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
        (∀ i, 3 ≤ J.degree (f i)) → (∀ b, (univ.filter (fun x => c x = b)).card = 32) →
        cycleGraph 32 ⊑ J ∨ cycleGraph 64 ⊑ J := by
      intro V fin J dec s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
      have order : Fintype.card V = 64 := TwoTerminals.cardOfEqualParts c sizes
      by_cases has : cycleGraph 32 ⊑ J
      · exact Or.inl has
      have atS := HexagonNeighborhood.spanningCycleIffDeletedPath (G := J) s (by decide : 0 < 62) order
      have attach (y : V) (hy : y ∉ Set.range f) (i j : Fin 6) (yi : J.Adj y (f i))
          (yj : J.Adj y (f j)) : i = j := by
        have first (k : Fin 6) (e : J.Adj y (f k)) (z : V) (hz : z ∈ e.toWalk.support)
            (inHex : z ∈ Set.range f) : z = f k := by
          rcases (show z = y ∨ z = f k by simpa [Adj.toWalk] using hz) with rfl | eq
          · exact (hy inHex).elim
          · exact eq
        exact HexagonNeighborhood.sameShortAnchor c f no4 no8 yi.toWalk yj.toWalk
          (first i yi) (first j yj) (by change Even 2; decide) (by change 2 ≤ 6; decide)
      have right : (univ.filter (fun x => c x ≠ c s)).card = 32 := by
        have e : univ.filter (fun x => c x ≠ c s) = univ.filter (fun x => c x = !(c s)) := by
          ext x
          simp only [mem_filter,mem_univ,true_and]
          cases c x <;> cases c s <;> decide
        rw [e,sizes]
      have degree (x : V) (h : c x ≠ c s) : 3 ≤ J.degree x :=
        floor x (by rintro rfl; exact h rfl) (by rintro rfl; exact h color.symm)
      have excess := HexagonNeighborhood.excessOnDeficientSide J c s 3 (by omega) degree
        (show (univ.filter (fun x => c x = c s)).card ≤
          (univ.filter (fun x => c x ≠ c s)).card by rw [sizes,right])
      have gate (x : V) (d : ℕ) (lim : d ≤ 3) (mi : ∀ k (r : J.Walk x (f k)), d ≤ r.length)
          (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j))
          (lp : p.length = d) (lq : q.length = d) : i = j :=
        HexagonNeighborhood.uniqueNearestThroughThree c f no4 no8 lim mi p q lp lq
      have ears (i j : Fin 6) (p : J.Walk (f i) (f j)) (hp : p.IsPath)
          (ext : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) :
          p.length+(j-i).val ≠ 32 := HexagonNeighborhood.forbidEar f p hp ext (Or.inl rfl) (by decide) has
      have found := old V J s t c f order.le st ds dt floor conn color no4 no8 no16 healthy attach
        (HexagonNeighborhood.globalHexagonRetract c f no4) (HexagonNeighborhood.radiusThreeRetract c f no4 no8)
        gate ears (sizes (c s)) right excess
      exact found.elim Or.inl (fun h => Or.inr (atS.mpr h))
    constructor <;> intro V fin J dec s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
    all_goals
      have atHex := TwoTerminals.balancedHexagonTest J c f sizes no8 no16
      have cycle := solve V J s t c f st ds dt floor conn color no4 no8 no16 healthy sizes
    · exact (atHex.mp cycle).1
    · exact (atHex.mp cycle).2
  · exact fun h => main h.1 h.2

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1
