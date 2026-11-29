import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1

/-! Joining a triangle and a longer cycle in a packing off a perfect matching. -/
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))
abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

def PerfectEdges (M : Multiset (Sym2 V)) : Prop :=
  ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

def FullOff (A B : Multiset (Sym2 V)) : Prop := ∃ M, PerfectEdges M ∧ A + M = B

theorem FullOff.le {A B : Multiset (Sym2 V)} (h : FullOff A B) : A ≤ B := by
  obtain ⟨M,_,rfl⟩ := h
  exact Multiset.le_add_right .. 
def offMatch (V : Type*) [Fintype V] [DecidableEq V] : Set (Multiset (Sym2 V)) :=
  {A | FullOff A (allEdges V)}
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph

private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

private theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered]⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP'⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP']⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

private theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

theorem packing_switch_avoiding [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x (covered P) = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  classical
  obtain ⟨ps,hc,hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {x.val,z}) := by
    obtain ⟨P',lP,eP⟩ := hp S _ (edgeSwap_rule ..) c
    refine ⟨P',lP,eP.trans (equal_swap_image _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

private theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V]
private theorem matching_pairs (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = incidence u v t M) ∧
      ∀ S, compatible S ps →
        M.map (edgeSwap u v S) = M ∨ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,incidence,edge,symm.mp h,Outside]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,incidence,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,incidence,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(edgeSwap_rule u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(edgeSwap_rule u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(edgeSwap_rule ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold Outside at ha; tauto
          have bb : b = u ∨ b = v := by unfold Outside at hb; tauto
          rw [(edgeSwap_rule ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem packing_switch_with_matching [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : incidence u v w (covered P + M) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := family_pairs hne P
  obtain ⟨ms,hm,changeM⟩ := matching_pairs u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = incidence u v t (covered P + M) := by
    rw [incidence_add, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := select_from_list _ bound w ((counts w).trans hw)
  obtain ⟨Q,rel,eq⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel,
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

theorem perfectEdges_map {M : Multiset (Sym2 V)} (h : PerfectEdges M) (g : V ≃ V) :
    PerfectEdges (M.map (Sym2.map g)) := by
  obtain ⟨m,hi,hf,he⟩ := h
  refine ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp

variable [Fintype V]
theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) ∈ offMatch V := by
  obtain ⟨M,⟨m,inv,free,edge⟩,cov⟩ := full
  have full : (covered P + M) + E = allEdges V := by convert cov using 1; ac_rfl
  have nd := Multiset.nodup_of_le (show covered P + M ≤ allEdges V by
    rw [← full]; exact Multiset.le_add_right ..) (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  obtain ⟨z,hz,hi,Q,N,hl,hn,eq⟩ := packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  refine ⟨z,hz,(diff z).mpr hi,Q,hl,N,?_,?_⟩
  · rcases hn with rfl|rfl
    · exact ⟨m,inv,free,edge⟩
    · exact perfectEdges_map ⟨m,inv,free,edge⟩ _
  · calc _ = (covered Q + N) + E.map (edgeSwap u v {w,z}) := by ac_rfl
         _ = _ := by rw [eq,← Multiset.map_add,full,full_swap]
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset EvenJoinProof.AlspachSwitch

abbrev Decomposes {n : ℕ} (P : Family (Fin n)) := covered P ∈ offMatch (Fin n)

abbrev Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    Decomposes C ∧ lengths C = m

abbrev KCycle (n : ℕ) := Cycle (completeGraph (Fin n))
abbrev JoinStatement := ∀ n, Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
  3 ≤ a → 3+a ≤ b → b < n → 3+a+b ≤ n+1 → Realizes n (3 ::ₘ a ::ₘ b ::ₘ r) →
  Realizes n ((3+a) ::ₘ b ::ₘ r)
end EvenJoinProof.AlspachTransfer
namespace EvenJoinProof.AlspachSwitch
open EvenJoinProof.AlspachTransfer
theorem decomposes_iff_covered {n : ℕ} (P : Family (Fin n)) :
    Decomposes P ↔ covered P ∈ offMatch (Fin n) := Iff.rfl
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V] [Fintype V]
theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) ∈ offMatch V := by
  classical
  obtain ⟨M,hm,eq⟩ := full
  obtain ⟨m,mi,mf,me⟩ := hm
  have cov : (covered P + M) + E = allEdges V := by convert eq using 1; ac_rfl
  have nd := Multiset.nodup_of_le (show covered P + M ≤ allEdges V by
    rw [← cov]; exact Multiset.le_add_right ..) (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) cov
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  obtain ⟨cs,cnt,cShift⟩ := family_pairs hne P
  obtain ⟨ms,mc,mShift⟩ := matching_pairs u v M m mi mf me
  let ps := cs ++ ms
  have hc (t : V) : (pins ps).count t = incidence u v t (covered P + M) := by
    simp [ps,pins,incidence_add,←cnt,←mc]
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,x)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans ((diff x).mp (odd x x.property))))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered Q + E.map (edgeSwap u v {x.val,z}) ∈ offMatch V := by
    obtain ⟨Q,lQ,eQ⟩ := cShift S _ (edgeSwap_rule ..) (fun p hp => c p (List.mem_append_left _ hp))
    let N := M.map (edgeSwap u v S)
    have kn := mShift S (fun p hp => c p (List.mem_append_right _ hp))
    have hn : PerfectEdges N := by
      rcases kn with he|he
      · change PerfectEdges (M.map (edgeSwap u v S))
        rw [he]
        exact ⟨m,mi,mf,me⟩
      · change PerfectEdges (M.map (edgeSwap u v S))
        rw [he]
        exact perfectEdges_map ⟨m,mi,mf,me⟩ _
    refine ⟨Q,lQ,N,hn,?_⟩
    have ee : covered Q + N = (covered P + M).map (edgeSwap u v {x.val,z}) := by
      rw [eQ,←Multiset.map_add]
      apply equal_swap_image _ nd
      intro t ht
      simpa using h t ((hc t).trans ht)
    calc _ = (covered Q + N) + E.map (edgeSwap u v {x.val,z}) := by ac_rfl
         _ = _ := by rw [ee,←Multiset.map_add,cov,full_swap]
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(diff _).mpr ((hc _).symm.trans (hm x)),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture

open Classical in
def EvenJoinProof.EvenRealizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = m

def EvenJoinProof.EvenJoinCycles : Prop :=
  ∀ (n : ℕ), Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    EvenJoinProof.EvenRealizes n (3 ::ₘ a ::ₘ b ::ₘ r) →
    EvenJoinProof.EvenRealizes n ((3 + a) ::ₘ b ::ₘ r)

namespace EvenJoinProof.AlspachSwitch
variable {V : Type*} {G H : SimpleGraph V}
open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

variable [Fintype V] [DecidableEq V]
open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    PerfectEdges I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem count_covered_eq_coverage (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind ..,
      count_add, ih,coverage_cons]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
theorem realizes_off_matching (I : (completeGraph V).Subgraph) (P : Family V)
    (full : covered P + I.spanningCoe.edgeFinset.val = allEdges V) :
    ∃ D : Multiset (SimpleGraph.Cycle (completeGraph V \ I.spanningCoe)),
      IsCycleDecomposition _ D ∧ lengths D = lengths P := by
  classical
  apply realize_packing P
  intro e
  have h := congrArg (count e) full
  rw [count_add,count_covered_eq_coverage] at h
  induction e using Sym2.ind with
  | h a b =>
    rw [full_count] at h
    by_cases hi : I.Adj a b
    · have one := nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
        (mem_edgeFinset.mpr hi : s(a,b) ∈ I.spanningCoe.edgeFinset)
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [if_neg (fun hh => hh.2 hi)]
      rw [one,if_neg (I.adj_sub hi)] at h
      omega
    · have zero := count_eq_zero_of_notMem (show s(a,b) ∉ I.spanningCoe.edgeFinset.val from
        fun hm => hi (mem_edgeFinset.mp hm))
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [zero,add_zero] at h
      by_cases eq : a = b <;> simpa [eq,hi] using h

open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = allEdges V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,full_count]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = allEdges V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V, lengths P = lengths D ∧ covered P + M = allEdges V := by
  classical
  obtain ⟨P,lp,cov⟩ := transfer_family (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [count_covered_eq_coverage,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((decomposition_iff_coverage _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (edge_of_positive_coverage (by omega : 0 < coverage D e)))

def matchingFrom {V : Type*} (m : V → V) (hi : Function.Involutive m) (hf : ∀ x, m x ≠ x) :
    (completeGraph V).Subgraph where
  verts := Set.univ
  Adj x y := m x = y
  symm := ⟨by rintro x _ rfl; exact hi x⟩
  adj_sub := fun {x _} h e => hf x (h.trans e.symm)
  edge_vert := fun _ => Set.mem_univ _

theorem matchingFrom_perfect {V : Type*} (m : V → V) (hi : Function.Involutive m)
    (hf : ∀ x, m x ≠ x) : (matchingFrom m hi hf).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr (fun x => ⟨m x,rfl,fun _ h => Eq.symm h⟩)

theorem evenRealizes_iff {n : ℕ} {m : Multiset ℕ} :
    EvenJoinProof.EvenRealizes n m ↔ EvenJoinProof.AlspachTransfer.Realizes n m := by
  classical
  constructor
  · rintro ⟨J,hJ,C,hd,hl⟩
    let G := completeGraph (Fin n) \ J.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val :=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    obtain ⟨P,lp,cov⟩ := packing_from_decomposition J.spanningCoe.edgeFinset.val
      ((congrArg (· + _) (same _ _)).trans (matching_complement_edges J)) hd
    exact ⟨P,⟨_,perfect_matching_edges J hJ,cov⟩,lp.trans hl⟩
  · rintro ⟨P,⟨M,⟨mate,hi,hf,he⟩,cov⟩,hl⟩
    let J := matchingFrom mate hi hf
    have eq : J.spanningCoe.edgeFinset.val = M := by
      apply Multiset.ext.mpr
      intro e
      induction e using Sym2.ind with
      | h x y =>
        have mem : s(x,y) ∈ J.spanningCoe.edgeFinset.val ↔ mate x = y := by
          change s(x,y) ∈ J.spanningCoe.edgeFinset ↔ J.spanningCoe.Adj x y
          exact mem_edgeFinset
        rw [he]
        split_ifs with h
        · exact nodup_iff_count_eq_one.mp J.spanningCoe.edgeFinset.nodup _ (mem.mpr h)
        · exact count_eq_zero.mpr (mt mem.mp h)
    obtain ⟨C,dec,len⟩ := realizes_off_matching J P (eq.symm ▸ cov)
    exact ⟨J,matchingFrom_perfect ..,C,dec,len.trans hl⟩
end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
theorem off_card {n : ℕ} {E : Multiset (Sym2 (Fin n))} (h : E ∈ offMatch (Fin n)) :
    E.card = (allEdges (Fin n)).card - n / 2 := by
  classical
  obtain ⟨M,⟨mate,mi,mf,he⟩,full⟩ := h
  let J := matchingFrom mate mi mf
  have eq : J.spanningCoe.edgeFinset.val = M := by
    apply Multiset.ext.mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      have mem : s(x,y) ∈ J.spanningCoe.edgeFinset.val ↔ mate x = y := by
        change s(x,y) ∈ J.spanningCoe.edgeFinset ↔ J.spanningCoe.Adj x y
        exact mem_edgeFinset
      rw [he]
      split_ifs with h
      · exact nodup_iff_count_eq_one.mp J.spanningCoe.edgeFinset.nodup _ (mem.mpr h)
      · exact count_eq_zero.mpr (mt mem.mp h)
  have degree (x) : J.spanningCoe.degree x = 1 := by
    have eq' : J.spanningCoe.neighborFinset x = {mate x} := by
      ext z; simp only [mem_neighborFinset,Finset.mem_singleton]; exact eq_comm
    rw [← card_neighborFinset_eq_degree,eq',Finset.card_singleton]
  have k := J.spanningCoe.sum_degrees_eq_twice_card_edges
  simp only [degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at k
  change n = 2 * J.spanningCoe.edgeFinset.val.card at k
  rw [eq] at k
  have size := congrArg Multiset.card full
  rw [card_add] at size
  omega
end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset

def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) ∈ offMatch W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) ∈ offMatch W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

private def fourPins : Multiset (Sym2 (Fin 6)) := {s(0,2)}+{s(0,3)}+{s(1,4)}+{s(1,5)}

def rootOf {V : Type*} (c : V) (L : List V) : Multiset (Sym2 V) :=
  match L with
  | [] => 0
  | a :: A => route a A c

theorem arm_eq {V : Type*} (x c : V) (L : List V) :
    route x L c = {s(x,L.headD c)} + rootOf c L := by
  cases L <;> simp [rootOf,route]

private theorem roots_fixed {V : Type*} [DecidableEq V] (u v c : V) (L : List V)
    (h : Outside u v c) (privateL : ∀ y ∈ L, Outside u v y) :
    (∀ y, incidence u v y (rootOf c L) = 0) ∧
    ∀ S, (rootOf c L).map (edgeSwap u v S) = rootOf c L := by
  cases L with
  | nil => simp [rootOf,incidence]
  | cons y ys =>
    exact route_avoids_poles ys (privateL y (by simp)) h
      (fun z hz => privateL _ (by simp [hz]))

theorem switch_rooted_arms {V : Type*} [DecidableEq V] [Fintype V]
    (f : Fin 6 ↪ V) (ci ck cj ch : V) (I K J H : List V)
    (centers : ∀ z ∈ [ci,ck,cj,ch], Outside (f 0) (f 1) z)
    (priv : ∀ y ∈ I++K++J++H, Outside (f 0) (f 1) y)
    (pins : I.headD ci = f 2 ∧ K.headD ck = f 3 ∧ J.headD cj = f 4 ∧ H.headD ch = f 5)
    (tail : Multiset (Sym2 V)) (clear : ∀ y, incidence (f 0) (f 1) y tail = 0)
    (fixed : ∀ S, tail.map (edgeSwap (f 0) (f 1) S) = tail)
    (P : Family V)
    (full : covered P + (route (f 0) I ci + route (f 0) K ck + route (f 1) J cj +
      route (f 1) H ch + tail) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
    ((covered Q + (route (f 1) I ci + route (f 1) K ck + route (f 1) J cj + route (f 1) H ch + tail) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I ci + route (f 1) K ck + route (f 0) J cj + route (f 1) H ch + tail) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I ci + route (f 1) K ck + route (f 1) J cj + route (f 0) H ch + tail) ∈ offMatch V)) := by
  classical
  let u := f 0
  let v := f 1
  let core := fourPins.map (Sym2.map f)
  let D := rootOf ci I + rootOf ck K + rootOf cj J + rootOf ch H + tail
  change ∀ y, incidence u v y tail = 0 at clear
  change ∀ S, tail.map (edgeSwap u v S) = tail at fixed
  obtain ⟨i,fi⟩ := roots_fixed u v ci I (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨k,fk⟩ := roots_fixed u v ck K (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨j,fj⟩ := roots_fixed u v cj J (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨h,fh⟩ := roots_fixed u v ch H (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨pi,pk,pj,ph⟩ := pins
  have old : covered P + (core + D) ∈ offMatch V := by
    convert full using 1; rw [arm_eq,arm_eq (f 0) ck K,arm_eq (f 1) cj J,arm_eq (f 1) ch H,pi,pk,pj,ph]
    simp only [core,fourPins,Multiset.map_add,Multiset.map_singleton,Sym2.map_mk,D]
    ac_rfl
  obtain ⟨z,ne,hit,Q,len,sw⟩ := embedded_switch f 0 1 3 (by decide) fourPins (by decide)
    D (fun y => by change incidence u v y D = 0; simp [D,incidence_add,i,k,j,h,clear]) (fun S => by change D.map (edgeSwap u v S) = D; simp [D,Multiset.map_add,fi,fk,fj,fh,fixed]) P old
  have options : z=2 ∨ z=4 ∨ z=5 := by
    have check : ∀ w : Fin 6, w ≠ 3 → incidence 0 1 w fourPins = 1 → w=2 ∨ w=4 ∨ w=5 := by decide
    exact check z ne hit
  have build (a b d e : Fin 6) (eq : fourPins.map (pairSwitch 0 1 3 z) =
      {s(a,2)}+{s(b,3)}+{s(d,4)}+{s(e,5)}) :
      covered Q + (route (f a) I ci + route (f b) K ck + route (f d) J cj + route (f e) H ch + tail) ∈ offMatch V := by
    rw [eq] at sw
    convert sw using 1; rw [arm_eq,arm_eq (f b) ck K,arm_eq (f d) cj J,arm_eq (f e) ch H,pi,pk,pj,ph]
    simp only [D,Multiset.map_add,Multiset.map_singleton,Sym2.map_mk]
    ac_rfl
  refine ⟨Q,len,?_⟩
  rcases options with rfl|rfl|rfl
  · exact Or.inl (build 1 1 1 1 (by decide))
  · exact Or.inr (Or.inl (build 0 1 0 1 (by decide)))
  · exact Or.inr (Or.inr (build 0 1 1 0 (by decide)))

theorem switch_four_arms {V : Type*} [DecidableEq V] [Fintype V]
    (f : Fin 6 ↪ V) (c : V) (I K J H : List V)
    (center : Outside (f 0) (f 1) c)
    (priv : ∀ y ∈ I++K++J++H, Outside (f 0) (f 1) y)
    (pins : I.headD c = f 2 ∧ K.headD c = f 3 ∧ J.headD c = f 4 ∧ H.headD c = f 5)
    (P : Family V)
    (full : covered P + (route (f 0) I c + route (f 0) K c + route (f 1) J c +
      route (f 1) H c) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
    ((covered Q + (route (f 1) I c + route (f 1) K c + route (f 1) J c + route (f 1) H c) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I c + route (f 1) K c + route (f 0) J c + route (f 1) H c) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I c + route (f 1) K c + route (f 1) J c + route (f 0) H c) ∈ offMatch V)) := by
  have roots : ∀ z ∈ [c,c,c,c], Outside (f 0) (f 1) z := by simpa using center
  simpa using switch_rooted_arms f c c c c I K J H roots priv pins 0
    (by simp [incidence]) (by simp) P (by simpa using full)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def JunctionShape {n : ℕ} (loop : Bool) (r : Multiset ℕ) (p q e f : ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (u v : Fin n) (X Y E F : List (Fin n)), lengths P = r ∧
    (({u} + {v} + X + Y + E + F : Multiset (Fin n))).Nodup ∧
    X.length+1=p ∧ Y.length+1=q ∧ E.length+1=e ∧ F.length+1=f ∧
    covered P + (route u X (if loop then u else v) + route (if loop then v else u) Y v +
      (route u E v + route u F v)) ∈ offMatch (Fin n)

theorem read_two_routes {n} (u v : Fin n) (W E : List (Fin n))
    (nd : ({u}+{v}+W+E : Multiset (Fin n)).Nodup) (sz : 3 ≤ W.length+E.length+2) :
    ∃ C : KCycle n, C.length = W.length+E.length+2 ∧
      (C.edges : Multiset _) = route u W v + route u E v := by
  have good : (u :: (W ++ v :: E.reverse)).Nodup := by
    change ((u :: (W ++ v :: E.reverse) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert nd using 1
    simp only [←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,←singleton_add]; ac_rfl
  obtain ⟨C,len,eq⟩ := realize_polygon u (W ++ v :: E.reverse) good (by simp; omega)
  exact ⟨C,by simp at len; omega,by rw [eq,route_split,route_reverse]⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def cutWord {V} (I : List V) (x : V) (K : List V) := I.reverse ++ x :: K

theorem cut_route {V} (u v x : V) (I K : List V) :
    route u (cutWord I x K) v = route x I u + route x K v := by
  rw [cutWord,route_split,route_reverse]

theorem cut_at {V} (W : List V) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (sz : W.length+1=a+b) :
    ∃ I x K, W = cutWord I x K ∧ I.length+1=a ∧ K.length+1=b := by
  have h : a-1 < W.length := by omega
  refine ⟨(W.take (a-1)).reverse,W[a-1],W.drop (a-1+1),?_,?_,?_⟩
  · simp only [cutWord,List.reverse_reverse]
    rw [←List.drop_eq_getElem_cons h]
    exact (List.take_append_drop ..).symm
  · simp; omega
  · simp; omega

theorem coe_cut {V} (I K : List V) (x : V) :
    (cutWord I x K : Multiset V) = I + {x} + K := by
  simp only [cutWord,←Multiset.coe_add,Multiset.coe_reverse,←Multiset.cons_coe,←singleton_add]; ac_rfl

private theorem headD_member {V} (c : V) (W : List V) :
    W.headD c ∈ W ∨ W.headD c = c ∧ W.length = 0 := by
  cases W <;> simp

private theorem distinct_heads {V} (u v : V) (X Y : List V)
    (apart : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (noX : v ∉ X) (noY : u ∉ Y)
    (ok : u ≠ v ∨ X.length ≠ 0 ∨ Y.length ≠ 0) : X.headD u ≠ Y.headD v := by
  have h := headD_member u X; have k := headD_member v Y; grind

private theorem outside_head {V} (x u : V) (X : List V) (ne : x ≠ u) (no : x ∉ X) :
    x ≠ X.headD u := by have h := headD_member u X; grind

theorem cut_pins {V} (loop : Bool) (u v x y : V) (I K J H : List V)
    (names : (u :: v :: x :: y :: (I++K++J++H)).Nodup)
    (ok : loop = true ∨ ((I.length≠0 ∨ J.length≠0) ∧ (K.length≠0 ∨ H.length≠0)))
    (loops : loop = false ∨ ((I.length≠0 ∨ K.length≠0) ∧ (J.length≠0 ∨ H.length≠0))) :
    [x,y,I.headD u,K.headD (if loop then u else v),J.headD (if loop then v else u),H.headD v].Nodup := by
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,not_or] at names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals cases loop <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  all_goals first | (apply outside_head <;> grind) | (apply distinct_heads <;> grind) | grind

set_option maxHeartbeats 1200000 in

theorem cut_junction_shape {n m t a b c d e f : ℕ} (loop : Bool) (r : Multiset ℕ)
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (pinOK : loop = true ∨ ((a≠1 ∨ c≠1) ∧ (b≠1 ∨ d≠1)))
    (loopOK : loop = false ∨ (3 ≤ a+b ∧ 3 ≤ c+d))
    (small : e+a+d=t) (large : f+b+c=m) (lt' : 6 ≤ t) (tm : t ≤ m)
    (h : JunctionShape (n := n) loop r (a+b) (c+d) e f) :
    Realizes n (t ::ₘ m ::ₘ r) ∨ JunctionShape (n := n) (!loop) r (a+c) (b+d) e f := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,len,nd,lX,lY,lE,lF,full⟩ := h
  obtain ⟨I,x,K,rfl,li,lk⟩ := cut_at X a b pa pb lX
  obtain ⟨J,y,H,rfl,lj,lh⟩ := cut_at Y c d pc pd lY
  let k := if loop then u else v
  let j := if loop then v else u
  let Verts : Multiset (Fin n) := {u}+{v}+(I+{x}+K)+(J+{y}+H)+E+F
  have unique : Verts.Nodup := by simpa only [Verts,coe_cut] using nd
  have sublist (W R : Multiset (Fin n)) (eq : W+R=Verts) : W.Nodup :=
    Multiset.nodup_of_le (eq ▸ Multiset.le_add_right W R) unique
  have names : (u :: v :: x :: y :: (I++K++J++H++E++F)).Nodup := by
    change (((u :: v :: x :: y :: (I++K++J++H++E++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert unique using 1
    simp only [Verts,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,not_or] at names
  have pins : [x,y,I.headD u,K.headD k,J.headD j,H.headD v].Nodup := by
    apply cut_pins loop u v x y I K J H
    · apply List.nodup_cons.mpr
      have h : (u :: v :: x :: y :: (I++K++J++H)).Nodup := by
        change (((u :: v :: x :: y :: (I++K++J++H)) : List (Fin n)) : Multiset (Fin n)).Nodup
        apply sublist _ (E+F)
        simp only [Verts,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
      exact List.nodup_cons.mp h
    · rcases pinOK with l|h
      · exact .inl l
      · exact .inr (by omega)
    · rcases loopOK with l|h
      · exact .inl l
      · exact .inr (by omega)
  let g : Fin 6 ↪ Fin n := ⟨[x,y,I.headD u,K.headD k,J.headD j,H.headD v].get,pins.injective_get⟩
  have uvRoots : ∀ z ∈ [u,k,j,v], Outside x y z := by
    cases loop <;> simp [k,j,Outside] <;> grind
  have outs : ∀ z ∈ I++K++J++H++E++F, Outside x y z := by
    simp only [List.mem_append,Outside]; grind
  have ol (w) (hw : w = u ∨ w = v) : Outside x y w := by rcases hw with rfl|rfl <;> grind [Outside]
  obtain ⟨ce,fe⟩ := route_avoids_poles E (ol _ (.inl rfl)) (ol _ (.inr rfl)) (fun z h => outs z (by simp [h]))
  obtain ⟨cf,ff⟩ := route_avoids_poles F (ol _ (.inl rfl)) (ol _ (.inr rfl)) (fun z h => outs z (by simp [h]))
  obtain ⟨Q,lQ,out⟩ := switch_rooted_arms g u k j v I K J H uvRoots
    (fun z h => outs z (by simp only [List.mem_append] at h ⊢; tauto)) ⟨rfl,rfl,rfl,rfl⟩
    (route u E v + route u F v) (fun w => by change incidence x y w _ = 0; simp [incidence_add,ce,cf])
    (fun S => by change Multiset.map (edgeSwap x y S) _ = _; simp [map_add,fe,ff]) P (by
      rw [cut_route,cut_route] at full; convert full using 1; dsimp [k,j,g]; ac_rfl)
  have lQr : lengths Q = r := lQ.trans len
  have finish (w z : Fin n) (hw : w=x ∨ w=y) (hz : z=x ∨ z=y)
      (pack : covered Q + (route w I u + route z K k + route z J j + route w H v +
        (route u E v + route u F v)) ∈ offMatch (Fin n)) : Realizes n (t ::ₘ m ::ₘ r) := by
    have ndW : ({u}+{v}+cutWord I w H+E : Multiset (Fin n)).Nodup := by
      rcases hw with rfl|rfl
      · apply sublist _ ({y}+K+J+F); simp only [coe_cut,Verts]; ac_rfl
      · apply sublist _ ({x}+K+J+F); simp only [coe_cut,Verts]; ac_rfl
    have ndZ : ({k}+{j}+cutWord K z J+F : Multiset (Fin n)).Nodup := by
      cases loop <;> rcases hz with rfl|rfl
      all_goals first
        | (apply sublist _ ({y}+I+H+E); simp only [coe_cut,Verts,k,j,if_false,if_true,Bool.false_eq_true]; ac_rfl)
        | (apply sublist _ ({x}+I+H+E); simp only [coe_cut,Verts,k,j,if_false,if_true,Bool.false_eq_true]; ac_rfl)
    have wlen : (cutWord I w H).length+E.length+2=t := by simp [cutWord]; omega
    have zlen : (cutWord K z J).length+F.length+2=m := by simp [cutWord]; omega
    obtain ⟨A,la,ea⟩ := read_two_routes u v _ E ndW (by omega)
    let rem := if loop then F else F.reverse
    have ndR : ({k}+{j}+cutWord K z J+rem : Multiset (Fin n)).Nodup := by
      cases loop <;> simpa [rem] using ndZ
    have rl : rem.length=F.length := by cases loop <;> simp [rem]
    have rt : route k rem j = route u F v := by cases loop <;> simp [k,j,rem,route_reverse]
    obtain ⟨B,lb,eb⟩ := read_two_routes k j _ rem ndR (by omega)
    refine ⟨A ::ₘ B ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · convert pack using 1; simp only [covered,cons_bind,ea,eb,rt,cut_route]; ac_rfl
    · simp only [lengths,map_cons] at lQr ⊢; rw [la,wlen,lb,rl,zlen,lQr]
  rcases out with h|h|h
  · exact .inl (finish y y (.inr rfl) (.inr rfl) h)
  · right
    refine ⟨Q,u,v,cutWord I x J,cutWord K y H,E,F,lQr,?_,?_,?_,lE,lF,?_⟩
    · convert unique using 1; simp only [coe_cut,Verts]; ac_rfl
    · simp [cutWord]; omega
    · simp [cutWord]; omega
    · rw [cut_route,cut_route]
      cases loop <;> convert h using 1 <;> dsimp [k,j,g] <;> ac_rfl
  · exact .inl (finish x y (.inl rfl) (.inr rfl) h)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

def leaveEnds (E : Multiset (Sym2 V)) : Multiset V := E.bind Sym2.toMultiset

omit [Fintype V] [DecidableEq V] in
private theorem ends_cons (a b : V) (E : Multiset (Sym2 V)) :
    leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
  rw [leaveEnds, cons_bind]
  change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
  simp [leaveEnds]

omit [Fintype V] [DecidableEq V] in
private theorem ends_card (E : Multiset (Sym2 V)) : (leaveEnds E).card = 2 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b => rw [ends_cons]; simp; omega

omit [Fintype V] in
private theorem end_count (E : Multiset (Sym2 V)) (v : V) :
    0 < (leaveEnds E).count v ↔ ∃ w, s(v,w) ∈ E := by
  rw [count_pos, leaveEnds, mem_bind]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp hv)
    exact ⟨w,he⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩

theorem spread_to_isolate_map (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (u v : V)
    (hu : 0 < (leaveEnds E).count u) (hv : (leaveEnds E).count v = 0) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧
      u ::ₘ u ::ₘ leaveEnds F = v ::ₘ v ::ₘ leaveEnds E ∧
      ∃ S : Set V, F = E.map (edgeSwap u v S) := by
  classical
  have ne : u ≠ v := by rintro rfl; omega
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
  have nd : E.Nodup := nodup_iff_count_le_one.mpr (fun e =>
    (le_iff_count.mp sub e).trans (nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e))
  have no (t : V) : s(v,t) ∉ E := fun h => by
    have := (end_count E v).2 ⟨t,h⟩
    omega
  have ext (w : V) (hw : s(u,w) ∈ E) : Outside u v w := by
    constructor
    · rintro rfl
      have hl := mem_of_le sub hw
      exact ((mem_edgeFinset.mp hl) : _ ≠ _) rfl
    · rintro rfl
      exact no u (Sym2.eq_swap ▸ hw)
  obtain ⟨w,hw⟩ := (end_count E u).mp hu
  have hits (t : V) (h : s(u,t) ∈ E) : incidence u v t E = 1 := by
    simp [incidence, ext t h, count_eq_zero.mpr (no t), nodup_iff_count_eq_one.mp nd _ h]
  obtain ⟨z,zw,hz,Q,lQ,eqQ⟩ := switch_leave ne P E full w (hits w hw)
  have uz : s(u,z) ∈ E := by
    by_contra h
    simp [incidence, count_eq_zero.mpr h, count_eq_zero.mpr (no z)] at hz
  obtain ⟨D,hD⟩ := exists_cons_of_mem hw
  have diff : s(u,z) ≠ s(u,w) := by simp [zw, (ext w hw).1.symm]
  obtain ⟨R,hR⟩ := exists_cons_of_mem ((mem_cons.mp (hD ▸ uz)).resolve_left diff)
  rw [hR] at hD
  let f := edgeSwap u v ({w,z} : Set V)
  have fixed : R.map f = R := by
    convert Multiset.map_congr (f := f) (g := id) (s := R) rfl ?_ using 1
    · simp
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : s(a,b) ∈ E := hD ▸ (by simp [he])
      have nonv (a b : V) (h : s(a,b) ∈ E) : a ≠ v := by
        rintro rfl
        exact no b h
      have keep (x : V) (hx : s(u,x) ∈ R) : f s(u,x) = s(u,x) := by
        apply (edgeSwap_rule ..).keep _ _ (Or.inl rfl) (ext x (hD ▸ (by simp [hx])))
        have nd' := hD ▸ nd
        simp only [nodup_cons] at nd'
        rintro (rfl|rfl) <;> simp_all
      by_cases aU : a = u
      · subst a; exact keep b he
      by_cases bU : b = u
      · subst b
        rw [Sym2.eq_swap] at he ⊢
        exact keep a he
      exact (edgeSwap_rule ..).fixed _ _ (.inl ⟨⟨aU,nonv a b hab⟩,
        bU,nonv b a (Sym2.eq_swap ▸ hab)⟩)
  have move (x : V) (h : s(u,x) ∈ E) (sel : x ∈ ({w,z} : Set V)) :
      f s(u,x) = s(v,x) := by
    simpa [f] using (edgeSwap_rule u v ({w,z} : Set V)).flip u x (Or.inl rfl) (ext x h) sel
  refine ⟨Q,E.map f,lQ,eqQ,by simp,?_,⟨_,rfl⟩⟩
  rw [hD,map_cons,map_cons,move w hw (by simp),move z uz (by simp),fixed]
  simp only [ends_cons]
  simp only [← singleton_add]
  ac_rfl

omit [Fintype V] in

theorem spread_degree_bound (F : Multiset (Sym2 V))
    (size : F.card ≤ (leaveEnds F).toFinset.card + 1)
    (ev : ∀ x, (leaveEnds F).count x % 2 = 0) :
    (∀ x, (leaveEnds F).count x ≤ 4) ∧
    ∀ x y, 2 < (leaveEnds F).count x → 2 < (leaveEnds F).count y → x = y := by
  classical
  let S := (leaveEnds F).toFinset
  let d := fun x => (leaveEnds F).count x
  have low (x) (hx : x ∈ S) : 2 ≤ d x := by
    have hp := count_pos.mpr (mem_toFinset.mp hx)
    have := ev x
    dsimp [d]; omega
  have bound (T : Finset V) (sub : T ⊆ S) :
      (∑ x ∈ T, d x) + 2 * (S.card - T.card) ≤ 2 * F.card := by
    have h := Finset.sum_le_sum (s := S \ T)
      (fun x hx => low x (Finset.mem_sdiff.mp hx).1)
    have sum := Finset.sum_sdiff sub (f := d)
    have total : ∑ x ∈ S, d x = 2 * F.card := (toFinset_sum_count_eq _).trans (ends_card F)
    rw [total] at sum
    simp [Finset.card_sdiff_of_subset sub] at h
    omega
  change F.card ≤ S.card + 1 at size
  constructor
  · intro x
    by_cases hx : x ∈ S
    · have h := bound {x} (by simpa using hx)
      simp [d] at h; omega
    · have h : (leaveEnds F).count x = 0 := count_eq_zero.mpr (by simpa [S] using hx)
      omega
  · intro x y hx hy
    by_contra ne
    have mx : x ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have my : y ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have sub : ({x,y} : Finset V) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro mx my
    have h := bound {x,y} sub
    simp [ne,d] at h
    have := ev x
    have := ev y
    omega

omit [Fintype V] [DecidableEq V] in
theorem route_ends (x y : V) (L : List V) :
    leaveEnds (route x L y) = x ::ₘ y ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing x with
  | nil => simp [route,leaveEnds]; rfl
  | cons z L ih =>
    rw [route,ends_cons,ih]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [Fintype V] in
theorem cycle_degrees (C : Cycle (completeGraph V)) :
    (C.edges : Multiset (Sym2 V)).card = C.length ∧
    ∀ x, (leaveEnds C.edges).count x = if x ∈ C.walk.support then 2 else 0 := by
  classical
  obtain ⟨L,nd,_,len,e,hits⟩ := read_polygon C C.base C.walk.start_mem_support
  have ends : leaveEnds C.edges = ((C.base :: L : List V) : Multiset V) +
      ((C.base :: L : List V) : Multiset V) := by
    rw [e,route_ends]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl
  constructor
  · change C.walk.edges.length = C.walk.length
    exact C.walk.length_edges
  · intro x
    rw [ends,count_add]
    simp only [←hits x]
    by_cases hx : x ∈ C.base :: L
    · have h := nodup_iff_count_eq_one.mp (show (((C.base :: L : List V) : Multiset V)).Nodup from nd) x hx
      simp [hx,h]
    · simp [hx]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem edges_avoid_poles (u v : V) (D : Multiset (Sym2 V)) (hu : u ∉ leaveEnds D) (hv : v ∉ leaveEnds D) :
    (∀ w, incidence u v w D=0) ∧ ∀ S, D.map (edgeSwap u v S) = D := by
  have touches {x y : V} (h : s(x,y) ∈ D) : x ∈ leaveEnds D :=
    mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
  have clear (w : V) : s(u,w) ∉ D ∧ s(v,w) ∉ D := ⟨fun h => hu (touches h),fun h => hv (touches h)⟩
  refine ⟨fun w => by simp [incidence,(clear w).1,(clear w).2],?_⟩
  intro S
  convert Multiset.map_congr (f := edgeSwap u v S) (g := id) (s := D) rfl ?_ using 1
  · simp
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have ha := touches he
    have hb := touches (Sym2.eq_swap ▸ he)
    exact (edgeSwap_rule ..).fixed a b (.inl ⟨⟨fun e => hu (e ▸ ha),fun e => hv (e ▸ ha)⟩,
      ⟨fun e => hu (e ▸ hb),fun e => hv (e ▸ hb)⟩⟩)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

theorem switch_cut_loops {V : Type*} [DecidableEq V] [Fintype V]
    (P : Family V) (u v : V) (X Y : List V) (tail : Multiset (Sym2 V))
    (nd : (u::v::(X++Y)).Nodup) (avoid : ∀ z ∈ X++Y, z ∉ leaveEnds tail)
    (pack : covered P+(route u X u+route v Y v+tail) ∈ offMatch V)
    (a b c d : ℕ) (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d) (p3 : 3≤a+b) (q3 : 3≤c+d)
    (p : X.length+1=a+b) (q : Y.length+1=c+d) :
    ∃ (Q : Family V) (I K J H : List V) (x y : V), Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      X=cutWord I x K ∧ Y=cutWord J y H ∧ I.length+1=a ∧ K.length+1=b ∧ J.length+1=c ∧ H.length+1=d ∧
      ((covered Q+(route y I u+route y K u+route y J v+route y H v+tail) ∈ offMatch V) ∨
       (covered Q+(route x I u+route y K u+route x J v+route y H v+tail) ∈ offMatch V) ∨
       (covered Q+(route x I u+route y K u+route y J v+route x H v+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨I,x,K,rfl,il,kl⟩ := cut_at X a b pos.1 pos.2.1 p
  obtain ⟨J,y,H,rfl,jl,hl⟩ := cut_at Y c d pos.2.2.1 pos.2.2.2 q
  have order : (u::v::x::y::(I++K++J++H)).Nodup := by
    change (((u::v::x::y::(I++K++J++H)):List V) : Multiset V).Nodup
    convert (show (((u::v::(cutWord I x K ++ cutWord J y H)):List V):Multiset V).Nodup from nd) using 1
    simp only [←Multiset.cons_coe,←Multiset.coe_add,coe_cut,←singleton_add]; ac_rfl
  have pins := cut_pins true u v x y I K J H order (.inl rfl) (.inr (by omega))
  let g : Fin 6 ↪ V := ⟨[x,y,I.headD u,K.headD u,J.headD v,H.headD v].get,pins.injective_get⟩
  obtain ⟨clear,fixed⟩ := edges_avoid_poles x y tail (avoid x (by simp [cutWord])) (avoid y (by simp [cutWord]))
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at order
  obtain ⟨Q,len,out⟩ := switch_rooted_arms g u u v v I K J H
    (show ∀ z ∈ [u,u,v,v], Outside x y z by simp [Outside]; grind)
    (show ∀ z ∈ I++K++J++H, Outside x y z by simp only [List.mem_append,Outside]; grind)
    ⟨rfl,rfl,rfl,rfl⟩ tail clear fixed P (by rw [cut_route,cut_route] at pack; convert pack using 1; dsimp [g]; ac_rfl)
  exact ⟨Q,I,K,J,H,x,y,len,rfl,rfl,il,kl,jl,hl,out⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

private def joinedWord {V} (I : List V) (x : V) (J : List V) (v : V) (H : List V) (y : V) (K : List V) :=
  I.reverse ++ x :: (J ++ v :: (H.reverse ++ y :: K))

private theorem joined_route {V} (u v x y : V) (I K J H : List V) :
    route u (joinedWord I x J v H y K) u =
      route x I u + route x J v + route y H v + route y K u := by
  rw [joinedWord,route_split,route_split,route_split,route_reverse,route_reverse]; ac_rfl

private theorem joined_vertices {V} (I : List V) (x : V) (J : List V) (v : V) (H : List V) (y : V) (K : List V) :
    (joinedWord I x J v H y K : Multiset V) = (I : Multiset V)+{x}+J+{v}+H+{y}+K := by
  simp only [joinedWord,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl

theorem absorb_marked_loop {V} [DecidableEq V] [Fintype V] (P : Family V) (u v : V) (X Y : List V)
    (tail : Multiset (Sym2 V)) (nd : (u::v::(X++Y)).Nodup) (avoid : ∀ z ∈ X++Y, z ∉ leaveEnds tail)
    (pack : covered P+(route u X u+route v Y v+tail) ∈ offMatch V)
    (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (cut : X.length+1=i+j) (xl : 2 ≤ X.length) (yl : 2 ≤ Y.length) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      ((∃ W : List V, (W : Multiset V)=(X : Multiset V)+{v}+Y ∧ covered Q+(route u W u+tail) ∈ offMatch V) ∨
       (∃ (y : V) (I K W : List V), I.length+1=i ∧ K.length+1=j ∧ W.length=Y.length ∧
         ({y}+(I : Multiset V)+K+W : Multiset V) ≤ (X : Multiset V)+{v}+Y ∧
         covered Q+(route y W y+(route y I u+route y K u)+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨Q,I,K,J,H,x,y,len,hX,hY,li,lk,lj,lh,out⟩ := switch_cut_loops P u v X Y tail nd avoid pack
    i j 1 Y.length ⟨ip,jp,by omega,by omega⟩ (by omega) (by omega) cut (by omega)
  rw [hX,hY]
  refine ⟨Q,len,?_⟩
  rcases out with row|row|row
  · right
    refine ⟨y,I,K,J++v::H.reverse,li,lk,by simp [cutWord],?_,?_⟩
    · apply le_of_le_of_eq (Multiset.le_add_right _ ({x} : Multiset V))
      simp only [coe_cut,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    · convert row using 1; rw [route_split,route_reverse]; ac_rfl
  · left
    exact ⟨joinedWord I x J v H y K,by simp only [joined_vertices,coe_cut]; ac_rfl,
      by convert row using 1; rw [joined_route]; ac_rfl⟩
  · left
    exact ⟨joinedWord I x H v J y K,by simp only [joined_vertices,coe_cut]; ac_rfl,
      by convert row using 1; rw [joined_route]; ac_rfl⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

def leavePath (E : Multiset (Sym2 V)) := Relation.EqvGen (fun a b : V => s(a,b) ∈ E)

theorem adjacent_switch_components (u v : V) (S : Set V) (E : Multiset (Sym2 V))
    (link : s(u,v) ∈ E) (a b : V) :
    leavePath E a b ↔ leavePath (E.map (edgeSwap u v S)) a b := by
  classical
  let f := edgeSwap u v S
  have uv : f s(u,v) = s(u,v) := (edgeSwap_rule ..).fixed _ _ (.inr ⟨.inl rfl,.inr rfl⟩)
  have go (K : Multiset (Sym2 V)) (h : s(u,v) ∈ K) {i j : V} (walk : leavePath K i j) :
      leavePath (K.map f) i j := by
    have line : leavePath (K.map f) u v := .rel _ _ (mem_map.mpr ⟨_,h,uv⟩)
    have same (x : V) : leavePath (K.map f) x (Equiv.swap u v x) := by
      by_cases hx : x = u
      · subst x; simpa using line
      by_cases vx : x = v
      · subst x; rw [Equiv.swap_apply_right]; exact .symm _ _ line
      rw [Equiv.swap_apply_of_ne_of_ne hx vx]; exact .refl _
    induction walk with
    | rel x y mem =>
      have im : f s(x,y) ∈ K.map f := mem_map.mpr ⟨_,mem,rfl⟩
      change edgeSwap u v S s(x,y) ∈ K.map f at im
      rw [edgeSwap] at im
      split at im
      · rw [Sym2.map_mk] at im
        exact .trans _ _ _ (same x) (.trans _ _ _ (.rel _ _ im) (.symm _ _ (same y)))
      · exact .rel _ _ im
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨go E link,fun h => ?_⟩
  have back := go (E.map f) (mem_map.mpr ⟨_,link,uv⟩) h
  have inv : f ∘ f = id := funext (edgeSwap_involutive u v S)
  simpa only [Multiset.map_map,inv,Multiset.map_id] using back

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

def leaveNeighbors (E : Multiset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter (fun y => s(x,y) ∈ E)

theorem leaveNeighbors_card (E : Multiset (Sym2 V)) (u : V)
    (nd : E.Nodup) (loopless : ∀ x, s(x,x) ∉ E) :
    (leaveNeighbors E u).card = (leaveEnds E).count u := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveNeighbors,leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact loopless a (by simp)
      have no := (nodup_cons.mp nd).1
      have prev := ih (nodup_cons.mp nd).2 (fun x h => loopless x (by simp [h]))
      have ends : leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
        rw [leaveEnds,cons_bind]
        change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
        simp [leaveEnds]
      by_cases ha : u = a
      · subst u
        have eq : leaveNeighbors (s(a,b) ::ₘ E) a = insert b (leaveNeighbors E a) := by
          ext; simp [leaveNeighbors,ne]
        rw [eq,Finset.card_insert_of_notMem (by simpa [leaveNeighbors] using no),prev,ends]
        simp [ne]
      by_cases hb : u = b
      · subst u
        have eq : leaveNeighbors (s(a,b) ::ₘ E) b = insert a (leaveNeighbors E b) := by
          ext; simp [leaveNeighbors,ne.symm]
        have free : a ∉ leaveNeighbors E b := by simpa [leaveNeighbors,Sym2.eq_swap (a := b) (b := a)] using no
        rw [eq,Finset.card_insert_of_notMem free,prev,ends]
        simp [ne.symm]
      · have eq : leaveNeighbors (s(a,b) ::ₘ E) u = leaveNeighbors E u := by
          ext; simp [leaveNeighbors,ha,hb]
        rw [eq,prev,ends]; simp [ha,hb]

theorem transfer_incident_pair (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (u v : V) 
    (gap : (leaveEnds E).count v < (leaveEnds E).count u) :
    ∃ (Q : Family V) (R : Multiset (Sym2 V)) (w z : V), w ≠ z ∧ Outside u v w ∧ Outside u v z ∧
      E = s(u,w) ::ₘ s(u,z) ::ₘ R ∧
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + (s(v,w) ::ₘ s(v,z) ::ₘ R) ∈ offMatch V ∧
      E.map (edgeSwap u v ({w,z} : Set V)) = s(v,w) ::ₘ s(v,z) ::ₘ R := by
  classical
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  have nd := nodup_iff_count_le_one.mpr (fun e =>
    (le_iff_count.mp sub e).trans (nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e))
  have simple (t : V) : s(t,t) ∉ E := fun h => (show t ≠ t from mem_edgeFinset.mp (mem_of_le sub h)) rfl
  have ne : u ≠ v := by rintro rfl; omega
  let U := (leaveNeighbors E u).erase v
  let W := (leaveNeighbors E v).erase u
  let O := U \ W
  let N := W \ U
  have cardU : U.card = (leaveEnds E).count u - (if s(u,v) ∈ E then 1 else 0) := by
    by_cases h : s(u,v) ∈ E
    · rw [if_pos h,Finset.card_erase_of_mem (by simpa [leaveNeighbors] using h),leaveNeighbors_card _ _ nd simple]
    · simp [U,Finset.erase_eq_of_notMem (show v ∉ leaveNeighbors E u by simpa [leaveNeighbors] using h),
        h,leaveNeighbors_card _ _ nd simple]
  have cardW : W.card = (leaveEnds E).count v - (if s(u,v) ∈ E then 1 else 0) := by
    by_cases h : s(u,v) ∈ E
    · rw [if_pos h,Finset.card_erase_of_mem (by simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using h),
        leaveNeighbors_card _ _ nd simple]
    · simp [W,Finset.erase_eq_of_notMem (show u ∉ leaveNeighbors E v by
        simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using h),h,leaveNeighbors_card _ _ nd simple]
  have gap' : N.card < O.card := by
    have h := Finset.card_sdiff_add_card_inter U W
    have h' := Finset.card_sdiff_add_card_inter W U
    rw [Finset.inter_comm] at h'
    dsimp only [N,O]
    by_cases uv : s(u,v) ∈ E
    · have vm : u ∈ leaveNeighbors E v := by simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using uv
      have pos := Finset.card_pos.mpr ⟨_,vm⟩
      rw [leaveNeighbors_card _ _ nd simple] at pos
      simp only [if_pos uv] at cardU cardW; omega
    · simp only [if_neg uv] at cardU cardW; omega
  have outside (t : V) (mem : t ∈ O) : Outside u v t ∧ s(u,t) ∈ E ∧ s(v,t) ∉ E := by
    simp [O,U,W,leaveNeighbors] at mem
    have nu : t ≠ u := by rintro rfl; exact simple _ mem.1.2
    exact ⟨⟨nu,mem.1.1⟩,mem.1.2,by tauto⟩
  have one (t : V) (mem : t ∈ O) : incidence u v t E = 1 := by
    obtain ⟨out,yes,no⟩ := outside t mem
    simp [incidence,out,nodup_iff_count_eq_one.mp nd _ yes,count_eq_zero.mpr no]
  obtain ⟨w,mw,z,nz,zw,iz,Q,len,full⟩ := switch_leave_avoiding ne P E pack O N gap'
    (by apply Finset.disjoint_left.mpr; intro x hx hy; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
    one
  have mz : z ∈ O := by
    by_cases out : Outside u v z
    · have h := iz; rw [incidence,if_pos out] at h
      dsimp [Outside] at out
      simp [O,N,U,W,leaveNeighbors,out] at nz ⊢
      by_cases a : s(u,z) ∈ E <;> by_cases b : s(v,z) ∈ E <;>
        simp_all
    · simp [incidence,out] at iz
  obtain ⟨ow,uw,vw⟩ := outside w mw
  obtain ⟨oz,uz,vz⟩ := outside z mz
  obtain ⟨D,hD⟩ := exists_cons_of_mem uw
  have diff : s(u,z) ≠ s(u,w) := by simp [zw,ow.1.symm]
  obtain ⟨R,hR⟩ := exists_cons_of_mem ((mem_cons.mp (hD ▸ uz)).resolve_left diff)
  rw [hR] at hD
  let g := edgeSwap u v ({w,z} : Set V)
  have fixed : R.map g = R := by
    convert Multiset.map_congr (f := g) (g := id) (s := R) rfl ?_ using 1
    · simp
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have memE : s(a,b) ∈ E := hD ▸ (by simp [he])
      have nd' := hD ▸ nd
      simp only [nodup_cons,mem_cons,not_or] at nd'
      have no (x y : V) (h : s(x,y) ∈ R) (pole : x = u ∨ x = v) : y ≠ w ∧ y ≠ z := by
        have hE : s(x,y) ∈ E := hD ▸ (by simp [h])
        rcases pole with rfl|rfl
        · constructor <;> rintro rfl <;> tauto
        · constructor <;> rintro rfl <;> tauto
      by_cases ap : a = u ∨ a = v
      · by_cases bp : b = u ∨ b = v
        · exact (edgeSwap_rule ..).fixed _ _ (.inr ⟨ap,bp⟩)
        · exact (edgeSwap_rule ..).keep _ _ ap (by simpa [Outside,not_or] using bp)
            (by simpa using no a b he ap)
      · by_cases bp : b = u ∨ b = v
        · rw [Sym2.eq_swap] at he ⊢
          exact (edgeSwap_rule ..).keep _ _ bp (by simpa [Outside,not_or] using ap)
            (by simpa using no b a he bp)
        · exact (edgeSwap_rule ..).fixed _ _ (.inl ⟨by simpa [Outside,not_or] using ap,by simpa [Outside,not_or] using bp⟩)
  have gw : g s(u,w) = s(v,w) := by simpa [g] using (edgeSwap_rule u v ({w,z} : Set V)).flip u w (.inl rfl) ow (by simp)
  have gz : g s(u,z) = s(v,z) := by simpa [g] using (edgeSwap_rule u v ({w,z} : Set V)).flip u z (.inl rfl) oz (by simp)
  have mapped : E.map g = s(v,w) ::ₘ s(v,z) ::ₘ R := by rw [hD,map_cons,map_cons,gw,gz,fixed]
  exact ⟨Q,R,w,z,zw.symm,ow,oz,hD,len,mapped ▸ full,mapped⟩

theorem spread_to_neighbor (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (u v : V) (uv : s(u,v) ∈ E)
    (gap : (leaveEnds E).count v < (leaveEnds E).count u) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧
      u ::ₘ u ::ₘ leaveEnds F = v ::ₘ v ::ₘ leaveEnds E ∧
      ∀ x y, leavePath E x y ↔ leavePath F x y := by
  obtain ⟨Q,R,w,z,_,_,_,eq,len,full,mapped⟩ := transfer_incident_pair P E pack u v gap
  refine ⟨Q,_,len,full,by rw [←mapped,card_map],?_,?_⟩
  · rw [eq]
    simp only [leaveEnds,cons_bind]
    change u ::ₘ u ::ₘ (({v,w} : Multiset V) + ({v,z} + _)) = v ::ₘ v ::ₘ (({u,w} : Multiset V) + ({u,z} + _))
    have pair (a b : V) : ({a,b} : Multiset V) = {a} + {b} := (singleton_add ..).symm
    simp only [pair,←singleton_add]; ac_rfl
  · rw [←mapped]; exact adjacent_switch_components u v _ E uv

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem even_has_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (edge : G.Adj a b)
    (even : ∀ x, G.degree x % 2 = 0) : ∃ (v : V) (w : G.Walk v v), w.IsCycle := by
  classical
  by_contra! none
  have ac : G.IsAcyclic := fun _ w => none _ w
  have nonempty : Nonempty V := ⟨a⟩
  obtain ⟨x,y,w,path,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have len := longest a b edge.toWalk edge.isPath_toWalk
  have pos : ¬w.Nil := Walk.not_nil_iff_lt_length.mpr (by simp at len; omega)
  have one : G.degree x = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨w.snd,w.adj_snd pos,fun u adj => ac.eq_snd_of_adj_start path adj ?_⟩
    by_contra missing
    have p' := path.cons (h := adj.symm) missing
    have h := longest _ _ _ p'
    simp at h
  have := even x; omega

theorem partition_even_leave (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V)
    (par : ∀ x, (leaveEnds E).count x % 2 = 0) : ∃ C : Family V, covered C = E := by
  classical
  by_cases zero : E = 0
  · exact ⟨0,by simp [zero,covered]⟩
  have nd := nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have loopless (t : V) : s(t,t) ∉ E := fun h => (show t ≠ t from mem_edgeFinset.mp (mem_of_le sub h)) rfl
  let G : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ E
    symm := ⟨fun a b h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨loopless⟩ }
  have even (x : V) : G.degree x % 2 = 0 := by
    have eq : G.neighborFinset x = leaveNeighbors E x := by
      ext y; simp only [mem_neighborFinset,leaveNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    rw [←card_neighborFinset_eq_degree,eq,leaveNeighbors_card _ _ nd loopless]; exact par x
  obtain ⟨e,me⟩ := exists_mem_of_ne_zero zero
  obtain ⟨v,w,cycle⟩ : ∃ (v : V) (w : G.Walk v v), w.IsCycle := by
    induction e using Sym2.ind with
    | h a b => exact even_has_cycle G a b me even
  let f : G →g completeGraph V := ⟨id,fun h => G.ne_of_adj h⟩
  let A : Cycle (completeGraph V) := ⟨v,w.map f,cycle.map (f := f) Function.injective_id⟩
  have edgeEq : A.edges = w.edges := by
    change (w.map f).edges = w.edges
    rw [Walk.edges_map]; change w.edges.map (Sym2.map id) = _
    simp
  have le : (A.edges : Multiset (Sym2 V)) ≤ E := by
    apply le_iff_count.mpr
    intro t
    by_cases mem : t ∈ A.edges
    · have included : t ∈ E := by
        have ht := w.edges_subset_edgeSet (edgeEq ▸ mem)
        induction t using Sym2.ind with
        | h x y => exact ht
      have one := nodup_iff_count_eq_one.mp (show (A.edges : Multiset (Sym2 V)).Nodup from A.isCycle.isTrail.edges_nodup) t mem
      rw [one]; exact count_pos.mpr included
    · rw [count_eq_zero.mpr mem]; exact Nat.zero_le _
  let F := E - (A.edges : Multiset (Sym2 V))
  have sum : F + (A.edges : Multiset _) = E := tsub_add_cancel_of_le le
  have pF (t : V) : (leaveEnds F).count t % 2 = 0 := by
    have h := par t
    rw [←sum,leaveEnds,add_bind,count_add] at h
    change ((leaveEnds F).count t + (leaveEnds A.edges).count t) % 2 = 0 at h
    rw [(cycle_degrees A).2] at h
    split_ifs at h <;> omega
  obtain ⟨C,hC⟩ := partition_even_leave F ((tsub_le_self : F ≤ E).trans sub) pF
  refine ⟨A ::ₘ C,?_⟩
  change (A ::ₘ C).bind _ = E
  rw [cons_bind,←sum,add_comm]; exact congrArg (· + (A.edges : Multiset (Sym2 V))) hC
termination_by E.card
decreasing_by
  change F.card < E.card
  have pos := A.isCycle.three_le_length
  change 3 ≤ A.length at pos
  have h := congrArg Multiset.card sum
  rw [card_add,(cycle_degrees A).1] at h; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem ends_covered_cons (A : Cycle (completeGraph V)) (R : Family V) (t : V) :
    (leaveEnds (covered (A ::ₘ R))).count t =
      (if t ∈ A.walk.support then 2 else 0) + (leaveEnds (covered R)).count t := by
  change count t (((A ::ₘ R).bind _).bind _) = _
  rw [cons_bind,add_bind,count_add]
  rw [←(cycle_degrees A).2 t]; rfl

omit [Fintype V] in
theorem take_active (C : Family V) (z : V) (active : 0 < (leaveEnds (covered C)).count z) :
    ∃ A R, C = A ::ₘ R ∧ z ∈ A.walk.support := by
  induction C using Multiset.induction_on with
  | empty => simp [covered,leaveEnds] at active
  | cons A C ih =>
    by_cases h : z ∈ A.walk.support
    · exact ⟨A,C,rfl,h⟩
    rw [ends_covered_cons,if_neg h,zero_add] at active
    obtain ⟨B,Q,eq,mem⟩ := ih active
    exact ⟨B,A ::ₘ Q,by rw [eq,cons_swap],mem⟩

theorem one_junction_cycles (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V) (z : V)
    (high : (leaveEnds E).count z = 4)
    (other : ∀ x, x ≠ z → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) :
    ∃ (A B : Cycle (completeGraph V)) (R : Family V),
      covered (A ::ₘ B ::ₘ R) = E ∧ z ∈ A.walk.support ∧ z ∈ B.walk.support ∧
      (∀ x, x ∈ A.walk.support → x ∈ B.walk.support → x=z) ∧
      (∀ x, x ∈ A.walk.support ∨ x ∈ B.walk.support → (leaveEnds (covered R)).count x = 0) ∧
      (∀ x, (leaveEnds (covered R)).count x ≤ 2) := by
  classical
  obtain ⟨C,eq⟩ := partition_even_leave E sub (fun x => by
    by_cases h : x=z
    · subst x; omega
    · rcases other x h with a|a <;> omega)
  obtain ⟨A,P,rfl,za⟩ := take_active C z (by rw [eq]; omega)
  have second := congrArg (fun F => (leaveEnds F).count z) eq
  change (leaveEnds (covered (A ::ₘ P))).count z = _ at second
  rw [ends_covered_cons,if_pos za,high] at second
  obtain ⟨B,R,rfl,zb⟩ := take_active P z (by omega)
  have counts (x : V) := congrArg (fun F => (leaveEnds F).count x) eq
  have deg (x : V) : (if x ∈ A.walk.support then 2 else 0) +
      ((if x ∈ B.walk.support then 2 else 0) + (leaveEnds (covered R)).count x) =
        (leaveEnds E).count x := by simpa only [ends_covered_cons] using counts x
  have atZ := deg z
  rw [if_pos za,if_pos zb,high] at atZ
  refine ⟨A,B,R,eq,za,zb,?_,?_,?_⟩
  · intro x a b
    by_contra ne
    have row := deg x; rw [if_pos a,if_pos b] at row
    rcases other x ne with h|h <;> omega
  · intro x h
    by_cases ne : x=z
    · subst x; omega
    have row := deg x
    rcases h with a|b
    · rw [if_pos a] at row; rcases other x ne with h|h <;> omega
    · rw [if_pos b] at row; rcases other x ne with h|h <;> omega
  · intro x
    by_cases ne : x=z
    · subst x; omega
    have row := deg x
    rcases other x ne with h|h <;> omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in

theorem leavePath_add_link (E : Multiset (Sym2 V)) (u v x y : V) :
    leavePath (s(u,v) ::ₘ E) x y ↔
      leavePath E x y ∨ (leavePath E x u ∧ leavePath E v y) ∨
        (leavePath E x v ∧ leavePath E u y) := by
  let r := leavePath E
  have refl (a : V) : r a a := .refl _
  have symm {a b : V} : r a b → r b a := Relation.EqvGen.symm _ _
  have trans {a b c : V} : r a b → r b c → r a c := Relation.EqvGen.trans _ _ _
  constructor
  · intro h
    change r x y ∨ (r x u ∧ r v y) ∨ (r x v ∧ r u y)
    induction h with
    | rel a b step =>
      rcases mem_cons.mp step with e|mem
      · simp at e; rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [refl]
      · exact Or.inl (.rel _ _ mem)
    | refl => exact Or.inl (refl _)
    | symm a b _ ih =>
      rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact Or.inl (symm h)
      · exact Or.inr (Or.inr ⟨symm k,symm h⟩)
      · exact Or.inr (Or.inl ⟨symm k,symm h⟩)
    | trans a b c _ _ ih jh =>
      rcases ih with h|⟨h,k⟩|⟨h,k⟩ <;> rcases jh with j|⟨j,l⟩|⟨j,l⟩
      · exact Or.inl (trans h j)
      · exact Or.inr (Or.inl ⟨trans h j,l⟩)
      · exact Or.inr (Or.inr ⟨trans h j,l⟩)
      · exact Or.inr (Or.inl ⟨h,trans k j⟩)
      · exact Or.inr (Or.inl ⟨h,l⟩)
      · exact Or.inl (trans h l)
      · exact Or.inr (Or.inr ⟨h,trans k j⟩)
      · exact Or.inl (trans h l)
      · exact Or.inr (Or.inr ⟨h,l⟩)
  · have lift {a b : V} (h : r a b) : leavePath (s(u,v) ::ₘ E) a b := by
      induction h with
      | rel _ _ mem => exact .rel _ _ (mem_cons_of_mem mem)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    have link : leavePath (s(u,v) ::ₘ E) u v := .rel _ _ (mem_cons_self ..)
    rintro (h|⟨h,k⟩|⟨h,k⟩)
    · exact lift h
    · exact .trans _ _ _ (lift h) (.trans _ _ _ link (lift k))
    · exact .trans _ _ _ (lift h) (.trans _ _ _ (.symm _ _ link) (lift k))

theorem switch_preserves_linked_components (E : Multiset (Sym2 V)) (u v : V) (S : Set V) (x y : V) :
    leavePath (s(u,v) ::ₘ E) x y ↔ leavePath (s(u,v) ::ₘ E.map (edgeSwap u v S)) x y := by
  have uv := (edgeSwap_rule u v S).fixed u v (.inr ⟨.inl rfl,.inr rfl⟩)
  simpa only [map_cons,uv] using adjacent_switch_components u v S (s(u,v) ::ₘ E)
    (mem_cons_self ..) x y

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

variable {V : Type*} [DecidableEq V]

def CoversLeave (E : Multiset (Sym2 V)) (R : Finset V) : Prop :=
  ∀ x, ∃ y ∈ R, leavePath E x y

theorem isolated_path (E : Multiset (Sym2 V)) (v x : V)
    (iso : (leaveEnds E).count v = 0) (path : leavePath E v x) : x = v := by
  have step (a b : V) (h : s(a,b) ∈ E) : a ≠ v := by
    rintro rfl
    have mem : a ∈ leaveEnds E :=
      mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    exact (count_pos.mpr mem).ne' iso
  have lift {a b} (h : leavePath E a b) : a = v ↔ b = v := by
    induction h with
    | rel a b edge => exact iff_of_false (step a b edge) (step b a (Sym2.eq_swap ▸ edge))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact (lift path).mp rfl

theorem cover_remove_link (E : Multiset (Sym2 V)) (u v : V) (R : Finset V)
    (cover : CoversLeave (s(u,v) ::ₘ E) R) :
    ∃ R' : Finset V, R'.card ≤ R.card+1 ∧ CoversLeave E R' := by
  obtain ⟨z,hz,uz⟩ := cover u
  have either : leavePath E u z ∨ leavePath E v z := by
    rcases (leavePath_add_link E u v u z).mp uz with h|⟨_,h⟩|⟨_,h⟩
    · exact .inl h
    · exact .inr h
    · exact .inl h
  rcases either with h|h
  · refine ⟨insert v R,Finset.card_insert_le ..,fun x => ?_⟩
    obtain ⟨y,hy,p⟩ := cover x
    rcases (leavePath_add_link E u v x y).mp p with q|⟨q,_⟩|⟨q,_⟩
    · exact ⟨y,Finset.mem_insert_of_mem hy,q⟩
    · exact ⟨z,Finset.mem_insert_of_mem hz,.trans _ _ _ q h⟩
    · exact ⟨v,Finset.mem_insert_self ..,q⟩
  · refine ⟨insert u R,Finset.card_insert_le ..,fun x => ?_⟩
    obtain ⟨y,hy,p⟩ := cover x
    rcases (leavePath_add_link E u v x y).mp p with q|⟨q,_⟩|⟨q,_⟩
    · exact ⟨y,Finset.mem_insert_of_mem hy,q⟩
    · exact ⟨u,Finset.mem_insert_self ..,q⟩
    · exact ⟨z,Finset.mem_insert_of_mem hz,.trans _ _ _ q h⟩

theorem cover_switch_isolate (E : Multiset (Sym2 V)) (u v : V) (S : Set V)
    (ne : u ≠ v) (iso : (leaveEnds E).count v = 0)
    (R : Finset V) (cover : CoversLeave E R) :
    ∃ R' : Finset V, R'.card ≤ R.card ∧ CoversLeave (E.map (edgeSwap u v S)) R' := by
  obtain ⟨i,hi,vi⟩ := cover v
  have hv : v ∈ R := isolated_path E v i iso vi ▸ hi
  obtain ⟨z,hz,uz⟩ := cover u
  have nz : z ≠ v := by
    intro zeq
    exact ne (isolated_path E v u iso (zeq ▸ Relation.EqvGen.symm _ _ uz))
  have linked : CoversLeave (s(u,v) ::ₘ E.map (edgeSwap u v S)) (R.erase v) := by
    intro x
    obtain ⟨y,hy,p⟩ := cover x
    by_cases h : y = v
    · subst y
      have eq := isolated_path E v x iso (.symm _ _ p)
      subst x
      exact ⟨z,Finset.mem_erase.mpr ⟨nz,hz⟩,(switch_preserves_linked_components ..).mp
        ((leavePath_add_link ..).mpr (.inr (.inr ⟨.refl _,uz⟩)))⟩
    · exact ⟨y,Finset.mem_erase.mpr ⟨h,hy⟩,(switch_preserves_linked_components ..).mp
        ((leavePath_add_link ..).mpr (.inl p))⟩
  obtain ⟨R',bound,c⟩ := cover_remove_link _ u v _ linked
  exact ⟨R',by have := Finset.card_erase_add_one hv; omega,c⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

theorem split_six_junction {V : Type*} [DecidableEq V] [Fintype V]
    (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (z : V) (high : (leaveEnds E).count z = 6)
    (others : ∀ x, x ≠ z → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) :
    ∃ (Q : Family V) (F : Multiset (Sym2 V)) (v : V), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧ z ≠ v ∧
      (leaveEnds F).count z = 4 ∧ (leaveEnds F).count v = 4 ∧
      (∀ x, x ≠ z → x ≠ v → (leaveEnds F).count x = (leaveEnds E).count x) ∧
      ∀ x y, leavePath E x y ↔ leavePath F x y := by
  have mem : z ∈ leaveEnds E := count_pos.mp (by omega)
  obtain ⟨e,he,ze⟩ := mem_bind.mp mem
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp ze)
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  have ne : z ≠ v := mem_edgeFinset.mp (mem_of_le sub he)
  have vm : v ∈ leaveEnds E := mem_bind.mpr ⟨s(z,v),he,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right ..)⟩
  have low := (others v ne.symm).resolve_left (Nat.ne_of_gt (count_pos.mpr vm))
  obtain ⟨Q,F,len,full,sz,shift,path⟩ := spread_to_neighbor P E pack z v he (by omega)
  have counts (x : V) := congrArg (count x) shift
  refine ⟨Q,F,v,len,full,sz,ne,?_,?_,?_,path⟩
  · have h := counts z; simp [ne,high] at h; omega
  · have h := counts v; simp [ne.symm,low] at h; omega
  · intro x xz xv; simpa [xz,xv] using counts x

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem leaveEnds_handshaking (E : Multiset (Sym2 V)) : (leaveEnds E).card = 2 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h x y =>
      change ((s(x,y) ::ₘ E).bind Sym2.toMultiset).card = _
      rw [cons_bind,card_add]
      change 2 + (leaveEnds E).card = _
      simp only [card_cons]; omega

theorem excess_two_degrees (E : Multiset (Sym2 V))
    (excess : E.card = (leaveEnds E).toFinset.card + 2)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) :
    (∃ u, (leaveEnds E).count u = 6 ∧
      ∀ x, x ≠ u → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) ∨
    (∃ u v, u ≠ v ∧ (leaveEnds E).count u = 4 ∧ (leaveEnds E).count v = 4 ∧
      ∀ x, x ≠ u → x ≠ v → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) := by
  classical
  let D := leaveEnds E
  let S := D.toFinset
  let X := D - (S.val + S.val)
  have sc (x : V) : S.val.count x = if x ∈ S then 1 else 0 := by
    split_ifs with h
    · exact nodup_iff_count_eq_one.mp S.nodup _ h
    · exact count_eq_zero.mpr h
  have le : S.val + S.val ≤ D := by
    apply le_iff_count.mpr
    intro x
    rw [count_add, sc]
    split_ifs with h
    · have pos := count_pos.mpr (mem_toFinset.mp h)
      have ev := even x
      change D.count x % 2 = 0 at ev
      omega
    · omega
  have sum : X + (S.val + S.val) = D := tsub_add_cancel_of_le le
  have card : X.card = 4 := by
    have h := congrArg Multiset.card sum
    simp only [card_add] at h
    change X.card + (S.card + S.card) = D.card at h
    have hs := leaveEnds_handshaking E
    change D.card = 2 * E.card at hs
    change E.card = S.card + 2 at excess
    omega
  have counts (x : V) : X.count x + (S.val.count x + S.val.count x) = D.count x := by
    simpa only [count_add] using congrArg (count x) sum
  have evenX (x : V) : X.count x % 2 = 0 := by
    have h := counts x
    have e := even x
    change D.count x % 2 = 0 at e
    omega
  have active (x : V) (h : x ∈ X) : x ∈ S :=
    mem_toFinset.mpr (mem_of_le (tsub_le_self : X ≤ D) h)
  have low (x : V) (h : X.count x = 0) : D.count x = 0 ∨ D.count x = 2 := by
    have eq := counts x; rw [sc] at eq; split_ifs at eq <;> omega
  obtain ⟨u,hu⟩ := exists_mem_of_ne_zero (show X ≠ 0 by intro h; simp [h] at card)
  have pu := count_pos.mpr hu
  have eu := evenX u
  have cu := counts u
  rw [sc,if_pos (active u hu)] at cu
  have bu := count_le_card u X
  have pair {x y : V} (ne : x ≠ y) : X.count x + X.count y ≤ X.card := by
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · have sub : ({x,y} : Finset V) ⊆ X.toFinset := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_toFinset] using And.intro hx hy
        have b := Finset.sum_le_sum_of_subset_of_nonneg sub (f := fun i => X.count i)
          (fun i _ _ => Nat.zero_le _)
        simpa [ne,toFinset_sum_count_eq] using b
      · simpa [count_eq_zero.mpr hy] using count_le_card x X
    · simpa [count_eq_zero.mpr hx] using count_le_card y X
  by_cases four : X.count u = 4
  · left
    refine ⟨u,by change D.count u = 6; omega,fun x ne => low x ?_⟩
    have h := pair ne
    omega
  · have two : X.count u = 2 := by omega
    have exists_v : ∃ v ∈ X, v ≠ u := by
      by_contra! h
      have eq := eq_replicate_of_mem h
      have hc := congrArg (count u) eq
      simp [card,two] at hc
    obtain ⟨v,hv,vu⟩ := exists_v
    have pv := count_pos.mpr hv
    have ev := evenX v
    have bv := pair vu
    have cv := counts v
    rw [sc,if_pos (active v hv)] at cv
    right
    refine ⟨u,v,vu.symm,by change D.count u = 4; omega,by change D.count v = 4; omega,
      fun x xu xv => low x ?_⟩
    by_cases hx : x ∈ X
    swap
    · exact count_eq_zero.mpr hx
    have sub : ({x,u,v} : Finset V) ⊆ X.toFinset := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_toFinset] using And.intro hx (And.intro hu hv)
    have bound := Finset.sum_le_sum_of_subset_of_nonneg sub
      (f := fun i => X.count i) (fun i _ _ => Nat.zero_le _)
    rw [toFinset_sum_count_eq] at bound
    simp [xu,xv,vu.symm] at bound
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

def ActiveConnected (E : Multiset (Sym2 V)) : Prop :=
  ∀ x ∈ leaveEnds E, ∀ y ∈ leaveEnds E, leavePath E x y

theorem split_excess_witness (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (room : E.card ≤ Fintype.card V + 1) (excess : (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (leaveEnds F).toFinset.card = (leaveEnds E).toFinset.card + 1 ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R'.card ≤ R.card ∧ CoversLeave F R' ∧
      (ActiveConnected F → ActiveConnected E) ∧
      ∃ u v S, u ∈ leaveEnds E ∧ v ∉ leaveEnds E ∧ F = E.map (edgeSwap u v S) ∧
        2 ≤ (leaveEnds F).count u ∧ 2 ≤ (leaveEnds F).count v ∧
        (leaveEnds F).toFinset = insert v (leaveEnds E).toFinset := by
  classical
  let A := (leaveEnds E).toFinset
  have high : ∃ u, 2 < (leaveEnds E).count u := by
    by_contra! h
    have b := Finset.sum_le_sum (s := A) (fun x _ => h x)
    change (∑ x ∈ (leaveEnds E).toFinset, _) ≤ _ at b
    rw [toFinset_sum_count_eq,leaveEnds_handshaking] at b
    simp only [Finset.sum_const,smul_eq_mul] at b
    change A.card + 2 ≤ E.card at excess
    omega
  obtain ⟨u,hu⟩ := high
  obtain ⟨v,hv⟩ : ∃ v : V, v ∉ A := by
    by_contra! h
    have eq : A = Finset.univ := Finset.eq_univ_of_forall h
    change A.card+2 ≤ E.card at excess
    rw [eq,Finset.card_univ] at excess
    omega
  have zero : (leaveEnds E).count v = 0 := count_eq_zero.mpr (by simpa [A] using hv)
  have ne : u ≠ v := by rintro rfl; omega
  obtain ⟨Q,F,len,full,sz,shift,S,mapF⟩ := spread_to_isolate_map P E pack u v (by omega) zero
  have counts (x : V) := congrArg (count x) shift
  have active (x : V) : x ∈ (leaveEnds F).toFinset ↔ x = v ∨ x ∈ A := by
    have h := counts x
    simp only [A,mem_toFinset,← count_pos] at *
    by_cases xu : x = u
    · subst x; simp [ne] at h ⊢; omega
    by_cases xv : x = v
    · subst x; simp [xu,zero] at h ⊢; omega
    · simp [xu,xv] at h ⊢; omega
  have support : (leaveEnds F).toFinset = insert v A := by ext x; simpa using active x
  obtain ⟨T,bt,ct⟩ := cover_switch_isolate E u v S ne zero R cover
  refine ⟨Q,F,T,len,full,sz,by rw [support,Finset.card_insert_of_notMem hv],?_,bt,mapF ▸ ct,?_,?_⟩
  · intro x; have h := counts x; have := even x
    simp only [count_cons] at h; split_ifs at h <;> omega
  · intro connected x hx y hy
    have lift (z : V) (hz : z ∈ leaveEnds E) : z ∈ leaveEnds F :=
      mem_toFinset.mp ((active z).mpr (Or.inr (mem_toFinset.mpr hz)))
    have path := connected x (lift x hx) y (lift y hy)
    rw [mapF] at path
    have linked := (switch_preserves_linked_components E u v S x y).mpr
      ((leavePath_add_link ..).mpr (Or.inl path))
    rcases (leavePath_add_link ..).mp linked with p|⟨_,p⟩|⟨p,_⟩
    · exact p
    · have yv := isolated_path E v y zero p
      exact False.elim (hv (yv ▸ mem_toFinset.mpr hy))
    · have xv := isolated_path E v x zero (.symm _ _ p)
      exact False.elim (hv (xv ▸ mem_toFinset.mpr hx))

  · refine ⟨u,v,S,count_pos.mp (by omega),by simpa [A] using hv,mapF,?_,?_,support⟩
    · have h := counts u; have := even u; simp [ne] at h; omega
    · have h := counts v; simp [ne.symm,zero] at h; omega

theorem split_excess (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (room : E.card ≤ Fintype.card V + 1) (excess : (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (leaveEnds F).toFinset.card = (leaveEnds E).toFinset.card + 1 ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R'.card ≤ R.card ∧ CoversLeave F R' ∧
      (ActiveConnected F → ActiveConnected E) := by
  obtain ⟨Q,F,R',len,full,sz,sup,ev,bd,c,back,_⟩ :=
    split_excess_witness P E pack room excess even R cover
  exact ⟨Q,F,R',len,full,sz,sup,ev,bd,c,back⟩

theorem stop_before_odd_petals (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (room : E.card ≤ Fintype.card V + 1)
    (positive : (leaveEnds E).toFinset.card < E.card)
    (start : ActiveConnected E → (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (∀ x, (leaveEnds F).count x % 2 = 0) ∧
      R'.card ≤ R.card ∧ CoversLeave F R' ∧
      ((¬ ActiveConnected F ∧ F.card = (leaveEnds F).toFinset.card+1) ∨
        (ActiveConnected F ∧ F.card = (leaveEnds F).toFinset.card+2)) := by
  classical
  by_cases one : E.card = (leaveEnds E).toFinset.card+1
  · exact ⟨P,E,R,rfl,pack,rfl,even,le_rfl,cover,Or.inl ⟨fun h => by have := start h; omega,one⟩⟩
  by_cases two : ActiveConnected E ∧ E.card = (leaveEnds E).toFinset.card+2
  · exact ⟨P,E,R,rfl,pack,rfl,even,le_rfl,cover,Or.inr two⟩
  obtain ⟨Q,F,T,len,full,sz,sup,ev,b,c,back⟩ := split_excess P E pack room (by omega) even R cover
  have next (h : ActiveConnected F) : (leaveEnds F).toFinset.card + 2 ≤ F.card := by
    have neq : E.card ≠ (leaveEnds E).toFinset.card+2 := fun e => two ⟨back h,e⟩
    omega
  obtain ⟨Q',F',T',len',pack',sz',ev',b',c',done⟩ := stop_before_odd_petals Q F full (by omega)
    (by omega) next ev T c
  exact ⟨Q',F',T',len'.trans len,pack',sz'.trans sz,ev',b'.trans b,c',done⟩
termination_by E.card - (leaveEnds E).toFinset.card
decreasing_by omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem active_component_cover (F : Multiset (Sym2 V)) (R : Finset V) (cover : CoversLeave F R) :
    ∃ T : Finset V, T ⊆ (leaveEnds F).toFinset ∧
      T.card + (Fintype.card V - (leaveEnds F).toFinset.card) = R.card ∧
      ∀ x ∈ leaveEnds F, ∃ y ∈ T, leavePath F x y := by
  classical
  let S := (leaveEnds F).toFinset
  have iso (x : V) (h : x ∉ S) : (leaveEnds F).count x = 0 :=
    count_eq_zero.mpr (by simpa [S] using h)
  have incl : Sᶜ ⊆ R := by
    intro x hx
    obtain ⟨y,hy,p⟩ := cover x
    exact isolated_path F x y (iso x (Finset.mem_compl.mp hx)) p ▸ hy
  refine ⟨R \ Sᶜ,?_,?_,?_⟩
  · exact fun x hx => by simpa [S] using (Finset.mem_sdiff.mp hx).2
  · have h := Finset.card_sdiff_add_card_eq_card incl
    simpa only [Finset.card_compl] using h
  · intro x hx
    obtain ⟨y,hy,p⟩ := cover x
    have h : y ∈ S := by
      by_contra h
      have eq := isolated_path F y x (iso y h) (.symm _ _ p)
      exact h (eq ▸ mem_toFinset.mpr hx)
    exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,by simpa using h⟩,p⟩

theorem normalize_two_junctions (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (even : ∀ x, (leaveEnds E).count x % 2 = 0)
    (conn : ActiveConnected E) (excess : E.card = (leaveEnds E).toFinset.card+2) :
    ∃ Q F u v, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧ ActiveConnected F ∧ u ≠ v ∧
      (leaveEnds F).count u = 4 ∧ (leaveEnds F).count v = 4 ∧
      ∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2 := by
  rcases excess_two_degrees E excess even with ⟨u,six,rest⟩|⟨u,v,ne,du,dv,rest⟩
  · obtain ⟨Q,F,v,len,full,sz,ne,du,dv,others,path⟩ := split_six_junction P E pack u six rest
    have lift (x : V) (hx : x ∈ leaveEnds F) : x ∈ leaveEnds E := by
      by_cases xu : x = u
      · subst x; exact count_pos.mp (by omega)
      by_cases xv : x = v
      · subst x
        by_contra h
        have iso := count_eq_zero.mpr h
        have mem := count_pos.mp (show 0 < (leaveEnds F).count v by omega)
        obtain ⟨e,he,ve⟩ := mem_bind.mp (show v ∈ (leaveEnds F) from mem)
        obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp ve)
        have sub : F ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
        have vw : v ≠ w := mem_edgeFinset.mp (mem_of_le sub he)
        exact vw (isolated_path E v w iso ((path v w).mpr (.rel _ _ he))).symm
      · apply count_pos.mp
        rw [← others x xu xv]
        exact count_pos.mpr hx
    exact ⟨Q,F,u,v,len,full,sz,fun x hx y hy => (path x y).mp (conn x (lift x hx) y (lift y hy)),
      ne,du,dv,fun x xu xv => by rw [others x xu xv]; exact rest x xu⟩
  · exact ⟨P,E,u,v,rfl,pack,rfl,conn,ne,du,dv,rest⟩

theorem terminal_leaves (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (a b : ℕ) (size : E.card = 3+a+b) (room : E.card ≤ Fintype.card V + 1)
    (blt : b < Fintype.card V) (positive : (leaveEnds E).toFinset.card < E.card)
    (start : ActiveConnected E → (leaveEnds E).toFinset.card+2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0)
    (R : Finset V) (bound : R.card ≤ Fintype.card V - b) (cover : CoversLeave E R) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = 3+a+b ∧
      ((¬ ActiveConnected F ∧ (∃ T : Finset V, T.card ≤ a+2 ∧
        ∀ x ∈ leaveEnds F, ∃ y ∈ T, leavePath F x y) ∧ ∃ z, (leaveEnds F).count z = 4 ∧
        ∀ x, x ≠ z → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) ∨
       (ActiveConnected F ∧ ∃ u v, u ≠ v ∧ (leaveEnds F).count u = 4 ∧ (leaveEnds F).count v = 4 ∧
        ∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2)) := by
  classical
  obtain ⟨Q,F,R',len,full,sz,ev,bd,c,term⟩ :=
    stop_before_odd_petals P E pack room positive start even R cover
  rcases term with ⟨disc,one⟩|⟨conn,two⟩
  · obtain ⟨T,_,card,reps⟩ := active_component_cover F R' c
    have small := Finset.card_le_univ (leaveEnds F).toFinset
    obtain ⟨du,unique⟩ := spread_degree_bound F one.le ev
    have someHigh : ∃ z, 2 < (leaveEnds F).count z := by
      by_contra! h
      have inequality := Finset.sum_le_sum (s := (leaveEnds F).toFinset) (fun x _ => h x)
      rw [toFinset_sum_count_eq,leaveEnds_handshaking] at inequality
      simp at inequality; omega
    obtain ⟨z,hz⟩ := someHigh
    refine ⟨Q,F,len,full,sz.trans size,Or.inl ⟨disc,⟨T,by omega,reps⟩,z,?_,?_⟩⟩
    · have := du z; have := ev z; omega
    · intro x ne
      have le : ¬ 2 < (leaveEnds F).count x := fun h => ne (unique x z h hz)
      have := ev x; omega
  · obtain ⟨Q',F',u,v,l,p,k,c',ne,du,dv,rest⟩ := normalize_two_junctions Q F full ev conn two
    exact ⟨Q',F',l.trans len,p,k.trans (sz.trans size),Or.inr ⟨c',u,v,ne,du,dv,rest⟩⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem route_paths (E : Multiset (Sym2 V)) (a b : V) (L : List V)
    (sub : ∀ e ∈ route a L b, e ∈ E) (x : V) (hx : x ∈ a :: (L ++ [b])) :
    leavePath E a x := by
  induction L generalizing a with
  | nil =>
    simp at hx
    rcases hx with rfl|rfl
    · exact .refl _
    · exact .rel _ _ (sub _ (by simp [route]))
  | cons z L ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact .refl _
    · exact .trans _ _ _ (.rel _ _ (sub _ (by simp [route]))) (ih z (fun e he => sub e (by simp [route,he])) h)

omit [Fintype V] in
private theorem path_in_cycle (E : Multiset (Sym2 V)) (A : SimpleGraph.Cycle (completeGraph V))
    (sub : (A.edges : Multiset _) ≤ E) (z x : V) (hz : z ∈ A.walk.support) (hx : x ∈ A.walk.support) :
    leavePath E z x := by
  obtain ⟨W,_,_,_,ed,mem⟩ := read_polygon A z hz
  exact route_paths E z z W (fun e he => mem_of_le sub (ed ▸ he)) x (by
    have h := (mem x).mpr hx
    simp only [List.mem_cons,List.mem_append] at h ⊢
    tauto)

omit [Fintype V] in
theorem disconnected_junction_not_two_cycles (E : Multiset (Sym2 V)) (z : V)
    (high : (leaveEnds E).count z = 4) (disc : ¬ ActiveConnected E) :
    ¬ ∃ A B : SimpleGraph.Cycle (completeGraph V), (A.edges : Multiset _) + (B.edges : Multiset _) = E := by
  rintro ⟨A,B,rfl⟩
  have counts (x : V) : (leaveEnds ((A.edges : Multiset _) + (B.edges : Multiset _))).count x =
      (if x ∈ A.walk.support then 2 else 0) + (if x ∈ B.walk.support then 2 else 0) := by
    simp only [leaveEnds,add_bind,count_add]
    exact congrArg₂ (· + ·) ((cycle_degrees A).2 x) ((cycle_degrees B).2 x)
  rw [counts] at high
  have both : z ∈ A.walk.support ∧ z ∈ B.walk.support := by split_ifs at high <;> simp_all
  apply disc
  have path (x : V) (hx : x ∈ leaveEnds ((A.edges : Multiset _) + (B.edges : Multiset _))) :
      leavePath ((A.edges : Multiset _) + (B.edges : Multiset _)) z x := by
    have h := count_pos.mpr hx
    rw [counts] at h
    by_cases ha : x ∈ A.walk.support
    · exact path_in_cycle _ A (Multiset.le_add_right ..) z x both.1 ha
    · have hb : x ∈ B.walk.support := by split_ifs at h <;> simp_all
      exact path_in_cycle _ B (Multiset.le_add_left ..) z x both.2 hb
  exact fun x hx y hy => .trans _ _ _ (.symm _ _ (path x hx)) (path y hy)

theorem cover_cycle_with_outside_edge (E : Multiset (Sym2 V)) (B : SimpleGraph.Cycle (completeGraph V))
    (sub : (B.edges : Multiset _) ≤ E) (x y : V) (outside : x ∉ B.walk.support)
    (edge : s(x,y) ∈ E) (ne : y ≠ x) :
    ∃ R : Finset V, R.card ≤ Fintype.card V - B.length ∧ CoversLeave E R := by
  classical
  obtain ⟨W,nd,_,len,ed,mem⟩ := read_polygon B B.base B.walk.start_mem_support
  let S := (B.base :: W).toFinset
  have base : B.base ∈ S := by simp [S]
  have sx : x ∉ S := by simpa [S,←mem x] using outside
  have xc : x ∈ Sᶜ := Finset.mem_compl.mpr sx
  have reach (z : V) (h : z ∈ S) : leavePath E z B.base := by
    apply Relation.EqvGen.symm
    exact route_paths E B.base B.base W (fun e he => mem_of_le sub (ed ▸ he)) z (by
      simp only [S,List.mem_toFinset,List.mem_cons] at h
      simp; tauto)
  let R := insert B.base (Sᶜ.erase x)
  have sc : S.card = B.length := by rw [len]; simpa [S] using List.toFinset_card_of_nodup nd
  have sz : (Sᶜ.erase x).card + 1 = Fintype.card V - B.length := by
    simpa [Finset.card_compl,sc] using Finset.card_erase_add_one xc
  refine ⟨R,(Finset.card_insert_le ..).trans sz.le,?_⟩
  intro w
  by_cases ws : w ∈ S
  · exact ⟨B.base,Finset.mem_insert_self ..,reach w ws⟩
  by_cases wx : w = x
  · subst w
    by_cases ys : y ∈ S
    · exact ⟨B.base,Finset.mem_insert_self ..,.trans _ _ _ (.rel _ _ edge) (reach y ys)⟩
    · exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,Finset.mem_compl.mpr ys⟩),.rel _ _ edge⟩
  · exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wx,Finset.mem_compl.mpr ws⟩),.refl _⟩

theorem spanning_split_connected (E F : Multiset (Sym2 V)) (sub : F ≤ allEdges V)
    (B : SimpleGraph.Cycle (completeGraph V)) (inE : (B.edges : Multiset _) ≤ E)
    (u v : V) (uB : u ∈ B.walk.support) (vB : v ∉ B.walk.support)
    (S : Set V) (image : F = E.map (edgeSwap u v S))
    (active : ∀ x ∈ leaveEnds F, x = v ∨ x ∈ B.walk.support)
    (du : 2 ≤ (leaveEnds F).count u) (dv : 2 ≤ (leaveEnds F).count v) :
    ActiveConnected F := by
  classical
  obtain ⟨W,nd,sz,_,ed,mem⟩ := read_polygon B u uB
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at sz)
  obtain ⟨b,L,hL⟩ := List.exists_cons_of_ne_nil (show K.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have keq : K = L.reverse ++ [b] := by simpa using congrArg List.reverse hL
  subst K
  let I := L.reverse
  change (u :: a :: (I ++ [b])).Nodup at nd
  have free (z : V) (h : z ∈ a :: (I ++ [b])) : Outside u v z :=
    ⟨fun eq => (List.nodup_cons.mp nd).1 (eq ▸ h),
     fun eq => vB (eq ▸ (mem z).mp (List.mem_cons_of_mem u h))⟩
  have inside : route a I b ≤ E := by
    apply le_trans _ inE
    rw [ed]
    change route a I b ≤ route u (a :: (I ++ [b])) u
    rw [route,route_split a b u I []]
    exact (le_add_of_nonneg_right (zero_le _)).trans (le_cons_self ..)
  have fixed := (route_avoids_poles I (free a (by simp)) (free b (by simp))
    (fun z h => free z (by simp [h]))).2 S
  have inF (e) (h : e ∈ route a I b) : e ∈ F := by
    rw [image]
    exact mem_of_le (map_le_map inside) (show e ∈ (route a I b).map (edgeSwap u v S) by rwa [fixed])
  have path (z : V) (h : z ∈ B.walk.support) (ne : z ≠ u) : leavePath F a z := by
    exact route_paths F a b I inF z ((List.mem_cons.mp ((mem z).mpr h)).resolve_left ne)
  have ndF : F.Nodup := Multiset.nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have simple (x : V) : s(x,x) ∉ F := fun h => (mem_edgeFinset.mp (mem_of_le sub h) : x ≠ x) rfl
  have attach (x y : V) (deg : 2 ≤ (leaveEnds F).count x) (poles : (x=u ∧ y=v) ∨ (x=v ∧ y=u)) :
      leavePath F a x := by
    obtain ⟨w,hw,wy⟩ : ∃ w ∈ leaveNeighbors F x, w ≠ y := by
      by_contra! none
      have subset : leaveNeighbors F x ⊆ {y} := by intro w hw; simp [none w hw]
      have bd := Finset.card_le_card subset
      rw [leaveNeighbors_card F x ndF simple,Finset.card_singleton] at bd
      omega
    have edge : s(x,w) ∈ F := (Finset.mem_filter.mp hw).2
    have wx : w ≠ x := by rintro rfl; exact simple _ edge
    obtain ⟨wu,wv⟩ : w ≠ u ∧ w ≠ v := by rcases poles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    have wm : w ∈ leaveEnds F := mem_bind.mpr ⟨_,edge,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right ..)⟩
    exact .trans _ _ _ (path w ((active w wm).resolve_left wv) wu) (.symm _ _ (.rel _ _ edge))
  have reach (x : V) (hx : x ∈ leaveEnds F) : leavePath F a x := by
    by_cases hu : x = u
    · subst x; exact attach u v du (.inl ⟨rfl,rfl⟩)
    by_cases hv : x = v
    · subst x; exact attach v u dv (.inr ⟨rfl,rfl⟩)
    exact path x ((active x hx).resolve_left hv) hu
  exact fun x hx y hy => .trans _ _ _ (.symm _ _ (reach x hx)) (reach y hy)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

def spareVertices (C : Family V) : Multiset V :=
  C.bind (fun A => A.walk.support.toFinset.val)

theorem spare_degrees (C : Family V) (x : V) :
    (leaveEnds (covered C)).count x = 2*(spareVertices C).count x := by
  induction C using Multiset.induction_on with
  | empty => simp [covered,leaveEnds,spareVertices]
  | cons A C ih =>
    rw [ends_covered_cons,ih]
    simp only [spareVertices,cons_bind,count_add]
    by_cases h : x ∈ A.walk.support
    · rw [if_pos h,nodup_iff_count_eq_one.mp A.walk.support.toFinset.nodup x (by simpa using h)]
      simp; omega
    · rw [if_neg h,count_eq_zero.mpr (show x ∉ A.walk.support.toFinset.val by simpa using h)]
      omega

private theorem uses_mem (C : Family V) (x : V) :
    x ∈ spareVertices C ↔ ∃ A ∈ C, x ∈ A.walk.support := by simp [spareVertices]

private theorem distinct_representatives (C : Family V) (T : Finset V)
    (nd : (spareVertices C).Nodup)
    (rep : ∀ A ∈ C, ∃ y ∈ T, y ∈ A.walk.support) : C.card ≤ T.card := by
  induction C using Multiset.induction_on generalizing T with
  | empty => simp
  | cons A C ih =>
    have row : spareVertices (A ::ₘ C) = A.walk.support.toFinset.val + spareVertices C := cons_bind .. 
    rw [row,nodup_add] at nd
    obtain ⟨z,hz,za⟩ := rep A (mem_cons_self ..)
    have zc : z ∉ spareVertices C := Multiset.disjoint_left.mp nd.2.2 (by simpa using za)
    have small := ih (T.erase z) nd.2.1 (by
      intro B hb
      obtain ⟨y,hy,yb⟩ := rep B (mem_cons_of_mem hb)
      have ne : y ≠ z := by rintro rfl; exact zc ((uses_mem C y).mpr ⟨B,hb,yb⟩)
      exact ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,yb⟩)
    rw [card_cons]; have := Finset.card_erase_add_one hz; omega

omit [DecidableEq V] in
private theorem path_stays_in_edges (A R : Multiset (Sym2 V)) (D : Multiset (Sym2 V)) (eq : A+R=D)
    (off : ∀ x ∈ leaveEnds A, x ∉ leaveEnds R) {x y : V} (p : leavePath D x y) :
    x ∈ leaveEnds A ↔ y ∈ leaveEnds A := by
  have touch (Q : Multiset (Sym2 V)) (u v : V) (uv : s(u,v) ∈ Q) : u ∈ leaveEnds Q :=
    mem_bind.mpr ⟨_,uv,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
  induction p with
  | rel a b h =>
    rw [←eq,mem_add] at h
    rcases h with l|r
    · exact iff_of_true (touch _ _ _ l) (touch _ _ _ (Sym2.eq_swap ▸ l))
    · exact iff_of_false (fun h => off _ h (touch _ _ _ r)) (fun h => off _ h (touch _ _ _ (Sym2.eq_swap ▸ r)))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem detached_cycles_bound (A B : SimpleGraph.Cycle (completeGraph V)) (C : Family V)
    (D : Multiset (Sym2 V)) (eq : covered (A ::ₘ B ::ₘ C) = D)
    (empty : ∀ x, x ∈ A.walk.support ∨ x ∈ B.walk.support → (leaveEnds (covered C)).count x=0)
    (low : ∀ x, (leaveEnds (covered C)).count x ≤ 2)
    (T : Finset V) (cover : ∀ x ∈ leaveEnds D, ∃ y ∈ T, leavePath D x y) :
    C.card+1 ≤ T.card := by
  classical
  let U := (A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V))
  have sum : U + covered C = D := by simpa only [U,covered,cons_bind,add_assoc] using eq
  have active (x : V) : x ∈ leaveEnds U ↔ x ∈ A.walk.support ∨ x ∈ B.walk.support := by
    rw [←count_pos]
    have counts : (leaveEnds U).count x = (leaveEnds A.edges).count x + (leaveEnds B.edges).count x := add_rfl x
    rw [counts,(cycle_degrees A).2,(cycle_degrees B).2]; split_ifs <;> simp_all
  have off (x : V) (hx : x ∈ leaveEnds U) : x ∉ leaveEnds (covered C) :=
    count_eq_zero.mp (empty x ((active x).mp hx))
  have inD {x : V} (h : x ∈ leaveEnds U ∨ x ∈ leaveEnds (covered C)) : x ∈ leaveEnds D := by
    simpa only [←sum,leaveEnds,add_bind,mem_add] using h
  have ba := (active A.base).mpr (.inl A.walk.start_mem_support)
  obtain ⟨z,hz,pz⟩ := cover A.base (inD (.inl ba))
  have zu := (path_stays_in_edges U _ D sum off pz).mp ba
  have nd : (spareVertices C).Nodup := nodup_iff_count_le_one.mpr (fun x => by
    have h := low x; rw [spare_degrees] at h; omega)
  have count := distinct_representatives C (T.erase z) nd (by
    intro K hk
    let R := C.erase K
    have decomp : covered (K ::ₘ R) = covered C := by rw [show K ::ₘ R=C from cons_erase hk]
    have rest : (K.edges : Multiset (Sym2 V)) + covered R = covered C := by simpa only [covered,cons_bind] using decomp
    have full : (K.edges : Multiset (Sym2 V)) + (U + covered R) = D := by rw [←sum,←rest]; ac_rfl
    have mc (x : V) : x ∈ leaveEnds K.edges ↔ x ∈ K.walk.support := by
      rw [←count_pos,(cycle_degrees K).2]; split_ifs <;> simp_all
    have clear (x : V) (hx : x ∈ leaveEnds K.edges) : x ∉ leaveEnds (U+covered R) := by
      have inc : x ∈ leaveEnds (covered C) := by rw [←rest,leaveEnds,add_bind]; exact mem_add.mpr (.inl hx)
      have noU : x ∉ leaveEnds U := fun h => off x h inc
      have lim := low x
      rw [←decomp,ends_covered_cons,if_pos ((mc x).mp hx)] at lim
      have noR := count_eq_zero.mp (show (leaveEnds (covered R)).count x=0 by omega)
      simpa only [leaveEnds,add_bind,mem_add,not_or] using And.intro noU noR
    have base := (mc K.base).mpr K.walk.start_mem_support
    obtain ⟨y,hy,path⟩ := cover K.base (by rw [←full,leaveEnds,add_bind]; exact mem_add.mpr (.inl base))
    have mem := (path_stays_in_edges _ _ _ full clear path).mp base
    have ne : y ≠ z := by
      rintro rfl; apply clear y mem; rw [leaveEnds,add_bind]; exact mem_add.mpr (.inl zu)
    exact ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,(mc y).mp mem⟩)
  have := Finset.card_erase_add_one hz; omega
where
  add_rfl (x : V) : (leaveEnds ((A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V)))).count x =
      (leaveEnds A.edges).count x + (leaveEnds B.edges).count x := by simp only [leaveEnds,add_bind,count_add]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem cycle_support_card (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length := by
  obtain ⟨W,nd,_,len,_,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  have eq : C.walk.support.toFinset = (C.base :: W).toFinset :=
    Finset.ext (fun x => by simpa using (mem x).symm)
  rw [eq,List.toFinset_card_of_nodup nd,len]; simp

omit [Fintype V] in
theorem meeting_start_excess (T A B : SimpleGraph.Cycle (completeGraph V)) (z : V)
    (zt : z ∈ T.walk.support) (za : z ∈ A.walk.support)
    (E : Multiset (Sym2 V))
    (edges : E = (T.edges : Multiset _) + (A.edges : Multiset _) + (B.edges : Multiset _)) :
    (leaveEnds E).toFinset.card < E.card ∧
    (ActiveConnected E → (leaveEnds E).toFinset.card+2 ≤ E.card) ∧
    (∀ x, (leaveEnds E).count x % 2 = 0) ∧
    (∀ x, x ∈ leaveEnds E ↔ x ∈ T.walk.support ∨ x ∈ A.walk.support ∨ x ∈ B.walk.support) := by
  classical
  have counts (x : V) : (leaveEnds E).count x = (if x ∈ T.walk.support then 2 else 0) +
      (if x ∈ A.walk.support then 2 else 0) + (if x ∈ B.walk.support then 2 else 0) := by
    rw [edges,leaveEnds,add_bind,add_bind,count_add,count_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((cycle_degrees T).2 x) ((cycle_degrees A).2 x))
      ((cycle_degrees B).2 x)
  have act (x : V) : x ∈ leaveEnds E ↔ x ∈ T.walk.support ∨ x ∈ A.walk.support ∨ x ∈ B.walk.support := by
    rw [← count_pos,counts]; split_ifs <;> simp_all
  let X := T.walk.support.toFinset
  let Y := A.walk.support.toFinset
  let Z := B.walk.support.toFinset
  have eq : (leaveEnds E).toFinset = (X ∪ Y) ∪ Z := by
    ext x; simpa [X,Y,Z,or_assoc] using act x
  have size : E.card = X.card + Y.card + Z.card := by
    simp only [edges,card_add,(cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,
      X,Y,Z,cycle_support_card]
  have first := Finset.card_union_add_card_inter X Y
  have second := Finset.card_union_add_card_inter (X ∪ Y) Z
  have hit : 0 < (X ∩ Y).card := Finset.card_pos.mpr ⟨z,by simp [X,Y,zt,za]⟩
  refine ⟨by rw [eq]; omega,?_,fun x => by rw [counts]; split_ifs <;> decide,act⟩
  intro connected
  suffices 0 < ((X ∪ Y) ∩ Z).card by rw [eq]; omega
  by_contra! h
  have no (x : V) (hx : x ∈ T.walk.support ∨ x ∈ A.walk.support) : x ∉ B.walk.support := by
    intro b
    have nz : 0 < ((X ∪ Y) ∩ Z).card := Finset.card_pos.mpr ⟨x,by simp [X,Y,Z,hx,b]⟩
    omega
  have step (x y : V) (hxy : s(x,y) ∈ E) : x ∈ B.walk.support ↔ y ∈ B.walk.support := by
    rw [edges,mem_add,mem_add] at hxy
    rcases hxy with (he|he)|he
    · exact iff_of_false (no x (.inl (T.walk.fst_mem_support_of_mem_edges he)))
        (no y (.inl (T.walk.snd_mem_support_of_mem_edges he)))
    · exact iff_of_false (no x (.inr (A.walk.fst_mem_support_of_mem_edges he)))
        (no y (.inr (A.walk.snd_mem_support_of_mem_edges he)))
    · exact iff_of_true (B.walk.fst_mem_support_of_mem_edges he) (B.walk.snd_mem_support_of_mem_edges he)
  have lift {x y : V} (p : leavePath E x y) : x ∈ B.walk.support ↔ y ∈ B.walk.support := by
    induction p with
    | rel a b edge => exact step a b edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have b := B.walk.start_mem_support
  exact no z (.inl zt) ((lift (connected B.base ((act _).mpr (.inr (.inr b))) z
    ((act _).mpr (.inl zt)))).mp b)

theorem prepare_meeting_join (P : Family V) (T A B : SimpleGraph.Cycle (completeGraph V))
    (ht : T.length = 3) (ha : 3 ≤ A.length)
    (z : V) (zt : z ∈ T.walk.support) (za : z ∈ A.walk.support)
    (E : Multiset (Sym2 V))
    (edges : E = (T.edges : Multiset _) + (A.edges : Multiset _) + (B.edges : Multiset _))
    (pack : covered P + E ∈ offMatch V) (room : E.card ≤ Fintype.card V + 1) :
    ∃ Q F R, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = 3+A.length+B.length ∧
      (leaveEnds F).toFinset.card < F.card ∧
      (ActiveConnected F → (leaveEnds F).toFinset.card+2 ≤ F.card) ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R.card ≤ Fintype.card V-B.length ∧ CoversLeave F R := by
  classical
  obtain ⟨pos,start,even,act⟩ := meeting_start_excess T A B z zt za E edges
  have size : E.card = 3+A.length+B.length := by
    simp only [edges,card_add,(cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,ht]
  have sub : (B.edges : Multiset _) ≤ E := by rw [edges]; exact Multiset.le_add_left .. 
  by_cases extra : ∃ x ∈ leaveEnds E, x ∉ B.walk.support
  · obtain ⟨x,hx,outside⟩ := extra
    obtain ⟨e,he,xe⟩ := mem_bind.mp hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp xe)
    have all : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
    have xy : x ≠ y := mem_edgeFinset.mp (mem_of_le all he)
    obtain ⟨R,bd,c⟩ := cover_cycle_with_outside_edge E B sub x y outside he xy.symm
    exact ⟨P,E,R,rfl,pack,size,pos,start,even,bd,c⟩
  push Not at extra
  have eqS : (leaveEnds E).toFinset = B.walk.support.toFinset := by
    ext x
    simpa only [mem_toFinset,List.mem_toFinset] using
      (Iff.intro (extra x) (fun h => (act x).mpr (.inr (.inr h))))
  have card : (leaveEnds E).toFinset.card = B.length := by rw [eqS,cycle_support_card]
  obtain ⟨Q,F,_,len,full,sz,sup,ev,_,_,_,u,v,S,hu,hv,image,du,dv,fs⟩ :=
    split_excess_witness P E pack room (by omega) even Finset.univ
      (fun x => ⟨x,Finset.mem_univ _,.refl _⟩)
  have subF : F ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
  have conn : ActiveConnected F := spanning_split_connected E F subF B sub u v (extra _ hu)
    (fun h => hv ((act v).mpr (.inr (.inr h)))) S image (fun x hx => by
      have h : x ∈ (leaveEnds F).toFinset := mem_toFinset.mpr hx
      rw [fs,Finset.mem_insert] at h
      exact h.imp_right (fun h => extra _ (mem_toFinset.mp h))) du dv
  let U := (leaveEnds F).toFinset
  let R := insert u Uᶜ
  have activeU : u ∈ leaveEnds F := count_pos.mp (by omega)
  refine ⟨Q,F,R,len,full,sz.trans size,by omega,fun _ => by omega,ev,?_,?_⟩
  · have bd := Finset.card_insert_le u Uᶜ
    rw [Finset.card_compl] at bd
    have maxCard := Finset.card_le_univ U
    change U.card = (leaveEnds E).toFinset.card+1 at sup
    change (insert u Uᶜ).card ≤ _
    omega
  · intro x
    by_cases hx : x ∈ leaveEnds F
    · exact ⟨u,Finset.mem_insert_self ..,conn x hx u activeU⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_compl.mpr (by simpa [U] using hx)),.refl _⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

private def joinCore (p q : Fin 6) := route p [2,3] p + route 5 [q] 4

theorem join_or_relocate {n} (f : Fin 6 ↪ Fin n) (q : Fin 6) (hq : q=0 ∨ q=1)
    (T : List (Fin n)) (nd : T.Nodup) (fresh : ∀ i, f i ∉ T) (P : Family (Fin n))
    (full : covered P + ((joinCore 0 q).map (Sym2.map f) + route (f 4) T (f 5)) ∈ offMatch (Fin n)) :
    (∃ C : Family (Fin n), covered C ∈ offMatch (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (T.length+6) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((joinCore 1 q).map (Sym2.map f) + route (f 4) T (f 5)) ∈ offMatch (Fin n)) := by
  have outside (i : Fin 6) (h₀ : i ≠ 0) (h₁ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₀ (f.injective e),fun e => h₁ (f.injective e)⟩
  obtain ⟨clear,fixed⟩ := route_avoids_poles T (outside 4 (by decide) (by decide))
    (outside 5 (by decide) (by decide)) (fun t ht => ⟨fun e => fresh 0 (e ▸ ht),fun e => fresh 1 (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) (joinCore 0 q)
    (by rcases hq with rfl|rfl <;> decide) _ clear fixed P full
  by_cases same : z=3
  · right
    have e : (joinCore 0 q).map (pairSwitch 0 1 2 z) = joinCore 1 q := by
      subst z; rcases hq with rfl|rfl <;> decide
    exact ⟨Q,lQ,e ▸ hQ⟩
  · left
    have possibilities : ∀ q z : Fin 6, (q=0 ∨ q=1) → z ≠ 2 → z ≠ 3 →
        incidence 0 1 z (joinCore 0 q) = 1 →
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [0,3,2,1] 4 ∨
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [1,2,3,0] 4 := by decide
    obtain ⟨A,ha,hs,he⟩ : ∃ A : List (Fin 6), (5 :: (A ++ [4])).Nodup ∧ A.length = 4 ∧
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 A 4 := by
      rcases possibilities q z hq hz same hi with h|h
      · exact ⟨[0,3,2,1],by decide,rfl,h⟩
      · exact ⟨[1,2,3,0],by decide,rfl,h⟩
    have hn : ((5 :: (A ++ [4])).map f ++ T).Nodup :=
      List.nodup_append.mpr ⟨(List.nodup_map_iff f.injective).mpr ha,nd,
        fun x hx _ ht eq => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          exact fresh i (eq ▸ ht)⟩
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 5) (A.map f ++ f 4 :: T) (by simpa using hn) (by simp [hs]; omega)
    refine ⟨C ::ₘ Q,?_,?_⟩
    · rw [he,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,route_split]
      rw [add_comm]; exact hQ
    · simp [hC,lQ,hs]; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachTransfer

open AlspachConjecture SimpleGraph Multiset EvenJoinProof.AlspachSwitch

theorem arrange_join {n} (P : Multiset (KCycle n)) (T A : KCycle n)
    (hd : Decomposes (T ::ₘ A ::ₘ P)) (ht : T.length = 3) :
    Realizes n ((3+A.length) ::ₘ lengths P) ∨
    ∃ T' Q, Decomposes (T' ::ₘ A ::ₘ Q) ∧ T'.length = 3 ∧ lengths Q = lengths P ∧
      ∃ z, z ∈ T'.walk.support ∧ z ∈ A.walk.support := by
  by_cases meeting : ∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support
  · exact Or.inr ⟨T,P,hd,ht,rfl,meeting⟩
  let u := T.base
  let y := A.base
  obtain ⟨D,ndT,_,lt',et,vt⟩ := read_polygon T u T.walk.start_mem_support
  obtain ⟨p,q,rfl⟩ : ∃ p q, D=[p,q] := ⟨_,_,List.eq_getElem_of_length_eq_two D (by omega)⟩
  obtain ⟨S,ndA,sz,len,ed,va⟩ := read_polygon A y A.walk.start_mem_support
  obtain ⟨i,W,rfl⟩ := List.exists_cons_of_ne_nil (show S ≠ [] by rintro rfl; simp at sz)
  obtain ⟨j,L,hL⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have ew : W = L.reverse ++ [j] := by simpa using congrArg List.reverse hL
  subst W
  let R := L.reverse
  have no (k : Fin n) (hk : k ∈ [u,p,q]) (hA : k ∈ y :: (i :: (R ++ [j]))) : False :=
    meeting ⟨k,(vt k).mp hk,(va k).mp hA⟩
  have names : [u,y,p,q,i,j].Nodup := by
    simp [List.nodup_cons] at ndT ndA ⊢
    simp [R] at no
    grind
  let f : Fin 6 ↪ Fin n := ⟨[u,y,p,q,i,j].get,names.injective_get⟩
  have rt : R.Nodup := by simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢; tauto
  have free : ∀ k, f k ∉ R := by
    have nt (k : Fin n) (hk : k ∈ [u,p,q]) : k ∉ R := fun h => no _ hk (by simp [h])
    have nA : ∀ k ∈ [y,i,j], k ∉ R := by
      simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢
      grind
    intro k
    have fk : f k ∈ [u,y,p,q,i,j] := List.get_mem [u,y,p,q,i,j] k
    simp at fk
    grind
  have ea : (A.edges : Multiset _) = route j [y] i + route i R j := by
    rw [ed]
    change route y (i :: (R ++ [j])) y = _
    simp only [route,route_split i j y R [],← singleton_add]
    ac_rfl
  have full := (decomposes_iff_covered _).mp hd
  have input : covered P + ((route (0 : Fin 6) [2,3] 0 + route 5 [1] 4).map (Sym2.map f) +
      route (f 4) R (f 5)) ∈ offMatch (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    simp only [covered,cons_bind] at full ⊢
    rw [et,ea] at full
    change _ + ((route u [p,q] u + route j [y] i) + route i R j) ∈ offMatch _
    convert full using 1
    ac_rfl
  have la : A.length = R.length + 3 := by simp [R] at len ⊢; omega
  obtain h|⟨Q,lQ,moved⟩ := join_or_relocate f 1 (Or.inr rfl) R rt free P input
  · obtain ⟨C,e,l⟩ := h
    exact Or.inl ⟨C,(decomposes_iff_covered _).mpr e,by simpa [la,lengths,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using l⟩
  · obtain ⟨T',lT,eT⟩ := realize_polygon y [p,q] (show [y,p,q].Nodup by
      simp [List.nodup_cons] at names ⊢; grind) (by simp)
    refine Or.inr ⟨T',Q,(decomposes_iff_covered _).mpr ?_,by simpa using lT,lQ,y,?_,A.walk.start_mem_support⟩
    · change covered Q + ((route (1:Fin 6) [2,3] 1 + route 5 [1] 4).map (Sym2.map f) + route i R j) ∈ offMatch _ at moved
      rw [Multiset.map_add,map_route,map_route] at moved
      simp only [covered,cons_bind] at moved ⊢
      rw [eT,ea]
      change _ + ((route y [p,q] y + route j [y] i) + route i R j) ∈ offMatch _ at moved
      convert moved using 1
      ac_rfl
    · apply T'.walk.fst_mem_support_of_mem_edges (u := p)
      change s(y,p) ∈ (T'.edges : Multiset (Sym2 (Fin n)))
      simp [eT,route]

theorem join_of_meeting {n}
    (meet : ∀ (Q : Multiset (KCycle n)) (T A : KCycle n) (b : ℕ),
      Decomposes (T ::ₘ A ::ₘ Q) → T.length = 3 → 3+A.length ≤ b → b < n →
      3+A.length+b ≤ n+1 → b ∈ lengths Q →
      (∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support) →
      Realizes n ((3+A.length) ::ₘ lengths Q)) (r : Multiset ℕ) (a b : ℕ)
    (hab : 3+a ≤ b) (hn : b < n) (room : 3+a+b ≤ n+1)
    (src : Realizes n (3 ::ₘ a ::ₘ b ::ₘ r)) : Realizes n ((3+a) ::ₘ b ::ₘ r) := by
  classical
  obtain ⟨C,hd,lc⟩ := src
  obtain ⟨T,hT,lt',rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lc
  obtain ⟨A,hA,la,tail⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase T) _ _).mpr rest
  let P := (C.erase T).erase A
  have lp : lengths P = b ::ₘ r := tail
  have dec : Decomposes (T ::ₘ A ::ₘ P) := by
    simpa only [P,cons_erase hA,cons_erase hT] using hd
  obtain yes|⟨T',Q,d,lT,lQ,v⟩ := arrange_join P T A dec lt'
  · simpa [lp,la] using yes
  · have row : lengths Q = b ::ₘ r := lQ.trans lp
    obtain h := meet Q T' A b d lT (by simpa [la] using hab) hn
      (by simpa [la] using room) (row ▸ mem_cons_self ..) v
    simpa [row,la] using h

end EvenJoinProof.AlspachTransfer

namespace EvenJoinProof.AlspachTransfer
open EvenJoinProof.AlspachSwitch AlspachConjecture SimpleGraph Multiset

def OneJunctionCompletion : Prop :=
  ∀ {n m t : ℕ} (Q : Family (Fin n)) (F : Multiset (Sym2 (Fin n))) (z : Fin n),
    covered Q + F ∈ offMatch (Fin n) → F.card = m+t → 6 ≤ t → t ≤ m →
    F.card ≤ n+1 → ¬ ActiveConnected F → (∃ R : Finset (Fin n), R.card < t ∧
      ∀ x ∈ leaveEnds F, ∃ y ∈ R, leavePath F x y) →
    (leaveEnds F).count z = 4 →
    (∀ x, x ≠ z → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) →
    (¬ ∃ A B : KCycle n, (A.edges : Multiset _) + (B.edges : Multiset _) = F) →
    Realizes n (t ::ₘ m ::ₘ lengths Q)

def TwoJunctionCompletion : Prop :=
  ∀ {n m t : ℕ} (Q : Family (Fin n)) (F : Multiset (Sym2 (Fin n))) (u v : Fin n),
    covered Q + F ∈ offMatch (Fin n) → F.card = m+t → 6 ≤ t → t ≤ m →
    F.card ≤ n+1 → ActiveConnected F → u ≠ v →
    (leaveEnds F).count u = 4 → (leaveEnds F).count v = 4 →
    (∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) →
    Realizes n (t ::ₘ m ::ₘ lengths Q)

theorem join_of_terminal_completions (one : OneJunctionCompletion) (two : TwoJunctionCompletion) :
    EvenJoinProof.AlspachTransfer.JoinStatement := by
  classical
  intro n _ _ r a b _ order bn room src
  apply join_of_meeting _ r a b order bn room src
  intro Q T A b hd ht ord ltBound rm bmem meeting
  obtain ⟨z,zt,za⟩ := meeting
  obtain ⟨B,memB,hB⟩ := Multiset.mem_map.mp bmem
  let P := Q.erase B
  let E := (T.edges : Multiset (Sym2 (Fin n))) + (A.edges : Multiset _) + (B.edges : Multiset _)
  have full : covered (T ::ₘ A ::ₘ B ::ₘ P) ∈ offMatch (Fin n) := by
    simpa only [P,cons_erase memB] using (decomposes_iff_covered _).mp hd
  have pack : covered P + E ∈ offMatch (Fin n) := by
    convert full using 1; simp only [covered,cons_bind,E]; ac_rfl
  have size : E.card = 3+A.length+B.length := by simp only [E,card_add,
    (cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,ht]
  change B.length = b at hB
  have lenA : 3 ≤ A.length := A.isCycle.three_le_length
  obtain ⟨P',F,R,ls,fp,fs,pos,st,ev,cap,c⟩ := prepare_meeting_join P T A B ht lenA z zt za E rfl pack
    (by simpa only [size,Fintype.card_fin,hB] using rm)
  obtain ⟨Q',D,l,d,sz,terminal⟩ := terminal_leaves P' F fp A.length B.length fs
    (by simpa only [fs,Fintype.card_fin,hB] using rm) (by simpa only [Fintype.card_fin,hB] using ltBound)
    pos st ev R cap c
  have names : lengths Q = B.length ::ₘ lengths Q' := by
    have l' : lengths Q' = lengths P := l.trans ls
    rw [l']; simpa only [lengths,P,map_cons] using congrArg (Multiset.map SimpleGraph.Cycle.length) (cons_erase memB).symm
  rw [names]
  rcases terminal with dis|con
  · obtain ⟨disc,⟨S,bd,cv⟩,u,du,other⟩ := dis
    exact one Q' D u d (by omega) (by omega) (by omega) (by omega) disc ⟨S,by omega,cv⟩ du other
      (disconnected_junction_not_two_cycles D u du disc)
  · obtain ⟨conn,u,v,ne,du,dv,other⟩ := con
    exact two Q' D u v d (by omega) (by omega) (by omega) (by omega) conn ne du dv other

end EvenJoinProof.AlspachTransfer

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

structure ChainLink (V : Type*) where
  root : V
  red : List V
  blue : List V

def chainStart {V : Type*} (v : V) : List (ChainLink V) → V
  | [] => v
  | row::_ => row.root

def chainLinks {V : Type*} (v : V) : List (ChainLink V) → Multiset (Sym2 V)
  | [] => 0
  | row::rows =>
    route row.root row.red (chainStart v rows) + route row.root row.blue (chainStart v rows) + chainLinks v rows

def chainVertices {V : Type*} : List (ChainLink V) → Multiset V
  | [] => 0
  | row::rows => {row.root} + (row.red : Multiset V) + (row.blue : Multiset V) + chainVertices rows

def ChainPacking {n : ℕ} (r : Multiset ℕ) (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (C : Family (Fin n)) : Prop :=
  ∃ P : Family (Fin n), lengths P = r ∧ 2 ≤ X.length ∧ 2 ≤ Y.length ∧
    ({v} + chainVertices rows + X + Y + spareVertices C).Nodup ∧
    covered P + (route (chainStart v rows) X (chainStart v rows) + route v Y v +
      chainLinks v rows + covered C) ∈ offMatch (Fin n)

theorem read_disconnected_chain {n t : ℕ} (Q : Family (Fin n)) (D : Multiset (Sym2 (Fin n))) (z : Fin n)
    (pack : covered Q + D ∈ offMatch (Fin n)) (disc : ¬ ActiveConnected D)
    (du : (leaveEnds D).count z = 4) (other : ∀ x, x ≠ z → (leaveEnds D).count x = 0 ∨ (leaveEnds D).count x = 2)
    (cover : ∃ T : Finset (Fin n), T.card < t ∧ ∀ x ∈ leaveEnds D, ∃ y ∈ T, leavePath D x y) :
    ∃ X Y C, ChainPacking (lengths Q) z [] X Y C ∧ C ≠ 0 ∧ C.card+2 ≤ t ∧
      D.card = (X.length+1)+(Y.length+1)+(lengths C).sum := by
  have sub : D ≤ allEdges (Fin n) := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  obtain ⟨A,B,C,eq,za,zb,only,off,low⟩ := one_junction_cycles D sub z du other
  obtain ⟨X,nX,sX,lX,eX,hX⟩ := read_polygon A z za
  obtain ⟨Y,nY,sY,lY,eY,hY⟩ := read_polygon B z zb
  have sum : (A.edges : Multiset (Sym2 (Fin n))) + (B.edges : Multiset _) + covered C = D := by
    simpa only [covered,cons_bind,add_assoc] using eq
  have nonempty : C ≠ 0 := by
    rintro rfl
    exact disconnected_junction_not_two_cycles D z du disc ⟨A,B,by simpa only [covered,zero_bind,add_zero] using sum⟩
  obtain ⟨T,bt,ct⟩ := cover
  have bound := detached_cycles_bound A B C D eq off low T ct
  have nxy : (z :: (X++Y)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp only [List.mem_append,not_or]; exact ⟨(List.nodup_cons.mp nX).1,(List.nodup_cons.mp nY).1⟩,?_⟩
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_cons.mp nX).2,(List.nodup_cons.mp nY).2,?_⟩
    intro i hi j hj h; subst j
    have iz := only i ((hX _).mp (List.mem_cons_of_mem _ hi)) ((hY _).mp (List.mem_cons_of_mem _ hj))
    exact (List.nodup_cons.mp nX).1 (iz ▸ hi)
  have nc : (spareVertices C).Nodup := nodup_iff_count_le_one.mpr (fun x => by
    have h := low x; rw [spare_degrees] at h; omega)
  have core : ({z}+(X : Multiset (Fin n))+Y : Multiset (Fin n)).Nodup := by
    change (((z :: (X++Y) : List (Fin n)) : Multiset (Fin n))).Nodup at nxy
    simpa only [←Multiset.cons_coe,←Multiset.coe_add,←singleton_add,add_assoc] using nxy
  have sep : Disjoint ({z}+(X : Multiset (Fin n))+Y : Multiset (Fin n)) (spareVertices C) := by
    apply Multiset.disjoint_left.mpr
    intro x hx hs
    have pos := count_pos.mpr hs
    have zero : (leaveEnds (covered C)).count x=0 := by
      apply off x
      simp only [mem_add,mem_singleton,Multiset.mem_coe] at hx
      rcases hx with (rfl|hx)|hy
      · exact .inl za
      · exact .inl ((hX _).mp (List.mem_cons_of_mem _ hx))
      · exact .inr ((hY _).mp (List.mem_cons_of_mem _ hy))
    rw [spare_degrees] at zero; omega
  have card (R : Family (Fin n)) : (covered R).card = (lengths R).sum := by
    induction R using Multiset.induction_on with
    | empty => simp [covered,lengths]
    | cons A R ih =>
      change ((A ::ₘ R).bind _).card = ((A ::ₘ R).map _).sum
      rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
      exact congrArg (A.length+·) ih
  refine ⟨X,Y,C,⟨Q,rfl,sX,sY,?_,?_⟩,nonempty,by omega,?_⟩
  · simpa only [chainVertices,add_zero] using (nodup_add.mpr ⟨core,nc,sep⟩)
  · simpa only [chainStart,chainLinks,add_zero,←eX,←eY,sum] using pack
  · have h := congrArg Multiset.card sum
    simpa only [card_add,(cycle_degrees A).1,(cycle_degrees B).1,lX,lY,card] using h.symm

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

theorem chainStart_mem {V} (v : V) (rows : List (ChainLink V)) :
    chainStart v rows ∈ {v} + chainVertices rows := by
  cases rows <;> simp [chainStart,chainVertices]

theorem chain_links_support {V} [DecidableEq V] (v x : V) (rows : List (ChainLink V))
    (off : x ∉ {v}+chainVertices rows) : x ∉ leaveEnds (chainLinks v rows) := by
  induction rows with
  | nil => simp [chainLinks,leaveEnds]
  | cons l R ih =>
    have sep : x≠v ∧ x≠l.root ∧ x∉l.red ∧ x∉l.blue ∧ x∉chainVertices R := by
      simpa [chainVertices,not_or,and_assoc] using off
    have nr : x ∉ {v}+chainVertices R := by simp [sep]
    have nz : x ≠ chainStart v R := by rintro rfl; exact nr (chainStart_mem ..)
    have routeOff (X : List V) (hx : x ∉ X) : x ∉ leaveEnds (route l.root X (chainStart v R)) := by
      rw [route_ends]; simp [sep.2.1,nz,hx]
    have red := routeOff l.red sep.2.2.1
    have blue := routeOff l.blue sep.2.2.2.1
    simpa only [chainLinks,leaveEnds,add_bind,mem_add,not_or] using And.intro (And.intro red blue) (ih nr)

theorem spare_word {n} (S : KCycle n) (C : Family (Fin n)) :
    ∃ y b J c, spareVertices (S ::ₘ C) = ({y}+(b::(J++[c]) : List (Fin n)) : Multiset (Fin n)) + spareVertices C ∧
      (S.edges : Multiset (Sym2 (Fin n))) = route y (b::(J++[c])) y ∧ S.length=J.length+3 := by
  obtain ⟨W,nd,sz,len,eq,mem⟩ := read_polygon S S.base S.walk.start_mem_support
  obtain ⟨b,K,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at sz)
  obtain ⟨c,L,lc⟩ := List.exists_cons_of_ne_nil (show K.reverse≠[] by simp; rintro rfl; simp at sz)
  have k : K=L.reverse++[c] := by simpa using congrArg List.reverse lc
  subst K
  have sets : S.walk.support.toFinset=(S.base::b::(L.reverse++[c])).toFinset :=
    Finset.ext (fun x => by simpa only [List.mem_toFinset] using (mem x).symm)
  refine ⟨S.base,b,L.reverse,c,?_,eq,by simp at len ⊢; omega⟩
  rw [spareVertices,cons_bind,sets,List.toFinset_val,nd.dedup]
  simp only [spareVertices,←Multiset.cons_coe,singleton_add]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem absorb_with_lengths {n} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {X Y : List (Fin n)} {S : KCycle n} {C : Family (Fin n)}
    (source : ChainPacking r v rows X Y (S ::ₘ C))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (sizes : X.length+1=i+j) :
    (∃ W, W.length+1=X.length+1+S.length ∧ ChainPacking r v rows W Y C) ∨
    (∃ row W, row.red.length+1=i ∧ row.blue.length+1=j ∧ W.length+1=S.length ∧ ChainPacking r v (row::rows) W Y C) := by
  classical
  obtain ⟨P,len,xl,yl,nd,full⟩ := source
  obtain ⟨y,b,J,c,vs,edges,ls⟩ := spare_word S C
  let Z := b::(J++[c])
  let u := chainStart v rows
  let R : Multiset (Fin n) := {v}+chainVertices rows
  let kept := R+Y+spareVertices C
  let moved := (X : Multiset (Fin n))+{y}+Z
  have unique : (kept+moved).Nodup := by
    rw [vs] at nd
    convert nd using 1; unfold kept moved R Z; ac_rfl
  obtain ⟨rest,eq⟩ := exists_cons_of_mem (show u ∈ kept by
    have h := chainStart_mem v rows
    exact mem_add.mpr (.inl (mem_add.mpr (.inl h))))
  have named : (u::y::(X++Z)).Nodup := by
    change (((u::y::(X++Z)):List (Fin n)):Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (Multiset.le_add_right _ rest)
    convert unique using 1; simp only [eq,moved,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  let tail := route v Y v + chainLinks v rows + covered C
  have avoid (w : Fin n) (hw : w ∈ X++Z) : w ∉ leaveEnds tail := by
    have wm : w ∈ moved := by simp at hw; simp [moved]; tauto
    have no : w ∉ kept := fun h => Multiset.disjoint_left.mp (nodup_add.mp unique).2.2 h wm
    have sep : w ∉ R ∧ w ∉ Y ∧ w ∉ spareVertices C := by simpa [kept,not_or,and_assoc] using no
    have nv : w ≠ v := fun e => sep.1 (by simp [R,e])
    have noLoop : w ∉ leaveEnds (route v Y v) := by rw [route_ends]; simp [nv,sep.2.1]
    have nc : w ∉ leaveEnds (covered C) := count_eq_zero.mp (by rw [spare_degrees,count_eq_zero.mpr sep.2.2])
    simpa only [tail,leaveEnds,add_bind,mem_add,not_or] using And.intro (And.intro noLoop (chain_links_support v w rows sep.1)) nc
  obtain ⟨Q,lQ,out⟩ := absorb_marked_loop P u y X Z tail named avoid (by
    convert full using 1; simp only [u,Z,tail,covered,cons_bind,edges]; ac_rfl) i j hi hj sizes xl (by simp [Z])
  rcases out with ⟨W,e,win⟩|⟨x,I,K,W,li,lk,lw,sub,win⟩
  · have card := congrArg Multiset.card e
    simp only [card_add,coe_card,card_singleton] at card
    have zlen : Z.length+1=S.length := by simp [Z,ls]
    refine .inl ⟨W,by omega,Q,lQ.trans len,by omega,yl,?_,?_⟩
    · convert unique using 1; rw [e]; unfold kept moved R; ac_rfl
    · convert win using 1; unfold tail u; ac_rfl
  · refine .inr ⟨⟨x,I,K⟩,W,li,lk,by simp [lw,Z,ls],Q,lQ.trans len,by simp [lw,Z],yl,?_,?_⟩
    · apply Multiset.nodup_of_le _ unique
      calc _ = kept + ({x}+(I : Multiset (Fin n))+K+W) := by unfold kept R; simp only [chainVertices]; ac_rfl
           _ ≤ _ := add_le_add le_rfl sub
    · convert win using 1; simp only [chainLinks,chainStart,u,tail]; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

def chainColorWord {V} (pick : ChainLink V → List V) (rows : List (ChainLink V)) : List V :=
  rows.flatMap (fun row => row.root :: pick row)

theorem chain_words_sub {V} (rows : List (ChainLink V)) :
    ((chainColorWord ChainLink.red rows : List V) : Multiset V) ≤ chainVertices rows ∧
    ((chainColorWord ChainLink.blue rows : List V) : Multiset V) ≤ chainVertices rows := by
  induction rows with
  | nil => simp [chainColorWord,chainVertices]
  | cons row rest ih =>
    simp only [chainColorWord,List.flatMap_cons,←Multiset.coe_add,←Multiset.cons_coe,←singleton_add,chainVertices]
    change _ + ((chainColorWord ChainLink.red rest : List V) : Multiset V) ≤ _ ∧
           _ + ((chainColorWord ChainLink.blue rest : List V) : Multiset V) ≤ _
    constructor
    · exact add_le_add (Multiset.le_add_right _ _) ih.1
    · exact add_le_add (by rw [add_right_comm]; exact Multiset.le_add_right _ _) ih.2

theorem chain_corridor {V} (v : V) (rows : List (ChainLink V)) (nonempty : rows ≠ []) :
    ∃ E F : List V, chainColorWord ChainLink.red rows = chainStart v rows :: E ∧
      chainColorWord ChainLink.blue rows = chainStart v rows :: F ∧
      chainLinks v rows = route (chainStart v rows) E v + route (chainStart v rows) F v := by
  induction rows with
  | nil => contradiction
  | cons row rest ih =>
    cases rest with
    | nil => exact ⟨row.red,row.blue,by simp [chainColorWord,chainStart],by simp [chainColorWord,chainStart],
        by simp [chainLinks,chainStart]⟩
    | cons next tail =>
      obtain ⟨E,F,red,blue,sub⟩ := ih (by simp)
      refine ⟨row.red++next.root::E,row.blue++next.root::F,?_,?_,?_⟩
      · change row.root :: (row.red ++ chainColorWord ChainLink.red (next::tail)) = _
        rw [red]; rfl
      · change row.root :: (row.blue ++ chainColorWord ChainLink.blue (next::tail)) = _
        rw [blue]; rfl
      · change _ + chainLinks v (next :: tail) = _
        rw [sub,route_split,route_split]
        dsimp only [chainStart]; ac_rfl

private theorem chainCorridor_route_size {V} (u v : V) (X : List V) : (route u X v).card = X.length+1 := by
  induction X generalizing u with
  | nil => simp [route]
  | cons a X ih => simp [route,ih]

theorem chain_edge_size {V} (v : V) (rows : List (ChainLink V)) :
    (chainLinks v rows).card = (chainColorWord ChainLink.red rows).length +
      (chainColorWord ChainLink.blue rows).length := by
  by_cases h : rows=[]
  · subst rows; simp [chainLinks,chainColorWord]
  · obtain ⟨R,B,a,b,d⟩ := chain_corridor v rows h
    simp only [a,b,d,card_add,chainCorridor_route_size,List.length_cons]

theorem chain_vertex_size {V} (rows : List (ChainLink V)) :
    (chainVertices rows).card + rows.length = (chainColorWord ChainLink.red rows).length +
      (chainColorWord ChainLink.blue rows).length := by
  induction rows with
  | nil => simp [chainVertices,chainColorWord]
  | cons a R ih =>
    simp only [chainVertices,chainColorWord,List.flatMap_cons,List.length_append,List.length_cons,
      card_add,card_singleton,coe_card] at ih ⊢
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

theorem end_loop_cuts (p q e f t m : ℕ) (lp : 3 ≤ p) (lq : 3 ≤ q)
    (total : p+q+e+f=t+m) (small : e+2 ≤ t) (large : f+2 ≤ m) :
    ∃ a b c d, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b=p ∧ c+d=q ∧ e+a+d=t ∧ f+b+c=m := by
  let a := max 1 (t-e-(q-1))
  let d := t-e-a
  exact ⟨a,p-a,q-d,d,by dsimp [a,d]; omega⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

theorem close_end_loops {n m t : ℕ} (P : Family (Fin n)) (u v : Fin n) (X Y E F : List (Fin n))
    (ndE : ({u}+{v}+X+Y+E : Multiset (Fin n)).Nodup)
    (ndF : ({u}+{v}+X+Y+F : Multiset (Fin n)).Nodup)
    (p3 : 2 ≤ X.length) (q3 : 2 ≤ Y.length) (ht : 6 ≤ t) (order : t ≤ m)
    (capE : E.length+3 ≤ t) (capF : F.length+3 ≤ m)
    (total : (X.length+1)+(Y.length+1)+(E.length+1)+(F.length+1)=t+m)
    (full : covered P+(route u X u+route v Y v+(route u E v+route u F v)) ∈ offMatch (Fin n)) :
    Realizes n (t ::ₘ m ::ₘ lengths P) ∨
      ∃ (Q : Family (Fin n)) (Z W : List (Fin n)), lengths Q=lengths P ∧
        (Z : Multiset (Fin n))+W=(X : Multiset (Fin n))+Y ∧
        covered Q+(route u Z v+route u W v+(route u E v+route u F v)) ∈ offMatch (Fin n) := by
  classical
  obtain ⟨a,b,c,d,pa,pb,pc,pd,ab,cd,small,large⟩ := end_loop_cuts (X.length+1) (Y.length+1)
    (E.length+1) (F.length+1) t m (by omega) (by omega) total (by omega) (by omega)
  have named : (u::v::(X++Y)).Nodup := by
    change (((u::v::(X++Y)):List (Fin n)):Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (Multiset.le_add_right _ (E : Multiset (Fin n)))
    convert ndE using 1; simp only [←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  have no (D : List (Fin n)) (nd : ({u}+{v}+X+Y+D : Multiset (Fin n)).Nodup)
      (w : Fin n) (mem : w ∈ X++Y) : w ∉ leaveEnds (route u D v) := by
    have h : w ∈ {u}+{v}+(X : Multiset (Fin n))+(Y : Multiset (Fin n)) := by
      simp at mem ⊢; tauto
    have hd := Multiset.disjoint_left.mp (nodup_add.mp nd).2.2 h
    have hdu : w ≠ u := fun eq => (List.nodup_cons.mp named).1 (List.mem_cons_of_mem v (eq ▸ mem))
    have hdv : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp named).2).1 (eq ▸ mem)
    have hd' : w ∉ D := hd
    rw [route_ends]; simp [hdu,hdv,hd']
  obtain ⟨Q,I,K,J,H,x,y,len,hX,hY,li,lk,lj,lh,out⟩ := switch_cut_loops P u v X Y _ named
    (fun w h => by simpa only [leaveEnds,add_bind,mem_add,not_or] using ⟨no E ndE w h,no F ndF w h⟩)
    full a b c d ⟨pa,pb,pc,pd⟩ (by omega) (by omega) ab.symm cd.symm
  subst X; subst Y
  have complete (w z : Fin n) (ww : w=x ∨ w=y) (zz : z=x ∨ z=y)
      (row : covered Q+(route w I u+route z K u+route z J v+route w H v+(route u E v+route u F v)) ∈ offMatch (Fin n)) :
      Realizes n (t ::ₘ m ::ₘ lengths P) := by
    have nd1 : ({u}+{v}+cutWord I w H+E : Multiset (Fin n)).Nodup := by
      rcases ww with rfl|rfl
      all_goals first
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({y}+K+J : Multiset (Fin n))); convert ndE using 1; simp only [coe_cut]; ac_rfl)
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({x}+K+J : Multiset (Fin n))); convert ndE using 1; simp only [coe_cut]; ac_rfl)
    have nd2 : ({u}+{v}+cutWord K z J+F : Multiset (Fin n)).Nodup := by
      rcases zz with rfl|rfl
      all_goals first
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({y}+I+H : Multiset (Fin n))); convert ndF using 1; simp only [coe_cut]; ac_rfl)
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({x}+I+H : Multiset (Fin n))); convert ndF using 1; simp only [coe_cut]; ac_rfl)
    have ss : (cutWord I w H).length+E.length+2=t := by simp [cutWord]; omega
    have ls : (cutWord K z J).length+F.length+2=m := by simp [cutWord]; omega
    obtain ⟨A,la,ea⟩ := read_two_routes u v _ E nd1 (by omega)
    obtain ⟨B,lb,eb⟩ := read_two_routes u v _ F nd2 (by omega)
    refine ⟨A ::ₘ B ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · convert row using 1; simp only [covered,cons_bind,ea,eb,cut_route]; ac_rfl
    · simp only [lengths,map_cons]; rw [la,lb,ss,ls,len]
  rcases out with h|h|h
  · exact .inl (complete y y (.inr rfl) (.inr rfl) h)
  · refine .inr ⟨Q,cutWord I x J,cutWord K y H,len,?_,?_⟩
    · simp only [coe_cut]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; ac_rfl
  · exact .inl (complete x y (.inl rfl) (.inr rfl) h)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

def armLengths (p q e f : ℕ) : Multiset ℕ := {p} + {q} + {e} + {f}

structure JunctionMoves (m t : ℕ) (G : Prop) (T : Multiset ℕ → Prop) (L : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  readout : ∀ p q e f, T (armLengths p q e f) → p+q=t → e+f=m → G
  slide : ∀ p q e f, 2 ≤ e → T (armLengths p q e f) →
    T (armLengths (p+1) q (e-1) f) ∨ T (armLengths p (q+1) (e-1) f) ∨ T (armLengths p q (e-1) (f+1))
  slideLoop : ∀ p q e f, 2 ≤ e → L p q e f →
    L (p+1) q (e-1) f ∨ L p q (e-1) (f+1)
  swapLoops : ∀ p q e f, L p q e f → L q p e f
  swapLinks : ∀ p q e f, L p q e f → L p q f e
  cutPaths : ∀ a b c d e f, 0 < a → 0 < b → 0 < c → 0 < d →
    (a ≠ 1 ∨ c ≠ 1) → (b ≠ 1 ∨ d ≠ 1) → e+a+d=t → f+b+c=m →
    T (armLengths (a+b) (c+d) e f) → G ∨ L (a+c) (b+d) e f
  cutLoops : ∀ a b c d e f, 0 < a → 0 < b → 0 < c → 0 < d →
    e+a+d=t → f+b+c=m → L (a+b) (c+d) e f → G ∨ T (armLengths (a+c) (b+d) e f)

variable {m t : ℕ} {G : Prop} {T : Multiset ℕ → Prop} {L : ℕ → ℕ → ℕ → ℕ → Prop}

private theorem interpolate_pair (M : JunctionMoves m t G T L) (p q e f : ℕ)
    (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (small : p+q ≤ t) (cross : t ≤ p+e) : G := by
  by_cases done : p+q=t
  · exact M.readout _ _ _ _ H done (by omega)
  by_cases fin : p+e=t
  · apply M.readout p e q f _ fin (by omega)
    convert H using 1; unfold armLengths; ac_rfl
  rcases M.slide p q e f (by omega) H with h|h|h
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
termination_by (t-(p+q),p+e-t)
decreasing_by all_goals decreasing_trivial

private theorem small_pair (M : JunctionMoves m t G T L) (order : t ≤ m) (p q e f : ℕ)
    (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (small : p+q ≤ t) : G := by
  by_cases cross : t ≤ p+e
  · exact interpolate_pair M _ _ _ _ H pos total small cross
  apply interpolate_pair M q p f e _ (by omega) (by omega) (by omega) (by omega)
  convert H using 1; unfold armLengths; ac_rfl

private theorem unit_link (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q f : ℕ) (H : T (armLengths p q 1 f)) (pos : 0 < p ∧ 0 < q ∧ 0 < f)
    (total : p+q+1+f=t+m) : G := by
  by_cases short : 1+q ≤ t
  · apply small_pair M order 1 q p f _ (by omega) (by omega) short
    convert H using 1; unfold armLengths; ac_rfl
  by_cases small : 1+p ≤ t
  · apply small_pair M order 1 p q f _ (by omega) (by omega) small
    convert H using 1; unfold armLengths; ac_rfl
  let c := q-(t-2)
  let b := p-1
  have TH : T (armLengths (1+b) (c+(t-2)) 1 f) := by
    rwa [show 1+b=p by dsimp [b]; omega,show c+(t-2)=q by dsimp [c]; omega]
  rcases M.cutPaths 1 b c (t-2) 1 f (by omega) (by dsimp [b]; omega) (by dsimp [c]; omega)
      (by omega) (by dsimp [c]; omega) (by omega) (by omega) (by dsimp [b,c]; omega) TH with g|loops
  · exact g
  let s := 1+c
  let l := b+(t-2)
  let d := min (t-2) (s-1)
  let i := t-1-d
  have bounds : 3 ≤ s ∧ t ≤ l ∧ 1 ≤ d ∧ d < s ∧ 1 ≤ i ∧ i < l ∧ i+(s-d) < q := by
    dsimp [s,l,d,i,c,b]; omega
  have LH : L (i+(l-i)) ((s-d)+d) 1 f := by
    rw [show i+(l-i)=l by omega,show (s-d)+d=s by omega]
    exact M.swapLoops _ _ _ _ loops
  rcases M.cutLoops i (l-i) (s-d) d 1 f (by omega) (by omega) (by omega) (by omega)
    (by dsimp [i]; omega) (by dsimp [s,l,i,b,c] at *; omega) LH with g|next
  · exact g
  · apply unit_link M lo order (l-i+d) (i+(s-d)) f _ (by omega) (by dsimp [s,l,b,c] at *; omega)
    convert next using 1; unfold armLengths; ac_rfl
termination_by q
decreasing_by omega

theorem finish_four_paths (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) : G := by
  by_cases one : e=1
  · subst e; exact unit_link M lo order p q f H (by omega) total
  rcases M.slide p q e f (by omega) H with h|h|h
  all_goals exact finish_four_paths M lo order _ _ _ _ h (by omega) (by omega)
termination_by e
decreasing_by all_goals omega

private theorem fit_second_link (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : L p q e f) (pos : 3 ≤ p ∧ 3 ≤ q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (first : e+2 ≤ t) : G := by
  by_cases fit : f+2 ≤ m
  · let i := max 1 (t-e-(q-1))
    let d := t-e-i
    have bounds : 0 < i ∧ i < p ∧ 0 < d ∧ d < q := by dsimp [d,i]; omega
    have LH : L (i+(p-i)) ((q-d)+d) e f := by
      rwa [show i+(p-i)=p by omega,show (q-d)+d=q by omega]
    rcases M.cutLoops i (p-i) (q-d) d e f (by omega) (by omega) (by omega) (by omega)
        (by dsimp [d,i]; omega) (by dsimp [d,i]; omega) LH with g|paths
    · exact g
    · exact finish_four_paths M lo order _ _ _ _ paths (by omega) (by omega)
  rcases M.slideLoop p q f e (by omega) (M.swapLinks _ _ _ _ H) with h|h
  all_goals exact fit_second_link M lo order _ _ _ _ (M.swapLinks _ _ _ _ h) (by omega) (by omega) (by omega)
termination_by f
decreasing_by all_goals omega

theorem finish_two_loops (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : L p q e f) (pos : 3 ≤ p ∧ 3 ≤ q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) : G := by
  by_cases fit : e+2 ≤ t
  · exact fit_second_link M lo order p q e f H pos total fit
  rcases M.slideLoop p q e f (by omega) H with h|h
  all_goals exact finish_two_loops M lo order _ _ _ _ h (by omega) (by omega)
termination_by e
decreasing_by all_goals omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def ParallelPaths {n : ℕ} (r sizes : Multiset ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (u v : Fin n) (Z : Multiset (List (Fin n))), lengths P=r ∧
    ({u}+{v}+Z.bind (fun s => (s : Multiset (Fin n)))).Nodup ∧
    Z.map (fun s => s.length+1)=sizes ∧ covered P + Z.bind (fun s => route u s v) ∈ offMatch (Fin n)

theorem parallel_iff_shape {n p q e f} {r : Multiset ℕ} :
    ParallelPaths (n := n) r (armLengths p q e f) ↔ JunctionShape (n := n) false r p q e f := by
  constructor
  · rintro ⟨P,u,v,Z,len,nd,sz,full⟩
    let size := fun s : List (Fin n) => s.length+1
    have eq : Z.map size = p ::ₘ q ::ₘ e ::ₘ f ::ₘ 0 := by
      convert sz using 1; simp only [armLengths,←singleton_add,add_zero]; ac_rfl
    classical
    obtain ⟨X,hX,sX,r₁⟩ := (map_eq_cons size Z _ _).mpr eq
    obtain ⟨Y,hY,sY,r₂⟩ := (map_eq_cons size _ _ _).mpr r₁
    obtain ⟨E,hE,sE,r₃⟩ := (map_eq_cons size _ _ _).mpr r₂
    obtain ⟨F,hF,sF,r₄⟩ := (map_eq_cons size _ _ _).mpr r₃
    have z : (((Z.erase X).erase Y).erase E).erase F = 0 := map_eq_zero.mp r₄
    have all : X ::ₘ Y ::ₘ E ::ₘ F ::ₘ 0 = Z := by
      rw [←z,cons_erase hF,cons_erase hE,cons_erase hY,cons_erase hX]
    rw [←all] at nd full
    simp only [cons_bind,zero_bind,add_zero] at nd full
    refine ⟨P,u,v,X,Y,E,F,len,?_,sX,sY,sE,sF,?_⟩
    · convert nd using 1; ac_rfl
    · convert full using 1; simp only [Bool.false_eq_true,if_false]; ac_rfl
  · rintro ⟨P,u,v,X,Y,E,F,len,nd,sX,sY,sE,sF,full⟩
    refine ⟨P,u,v,X ::ₘ Y ::ₘ E ::ₘ F ::ₘ 0,len,?_,?_,?_⟩
    · simp only [cons_bind,zero_bind,add_zero]; convert nd using 1; ac_rfl
    · simp only [map_cons,map_zero,sX,sY,sE,sF]; simp only [armLengths,←singleton_add,add_zero]; ac_rfl
    · simp only [cons_bind,zero_bind,add_zero]
      convert full using 1; simp only [Bool.false_eq_true,if_false]; ac_rfl

theorem read_parallel {n p q e f t m} {r : Multiset ℕ}
    (H : ParallelPaths (n := n) r (armLengths p q e f))
    (small : p+q=t) (large : e+f=m) (ht : 3 ≤ t) (hm : 3 ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  obtain ⟨P,u,v,X,Y,E,F,len,nd,sX,sY,sE,sF,full⟩ := parallel_iff_shape.mp H
  obtain ⟨A,la,ea⟩ := read_two_routes u v X Y (Multiset.nodup_of_le
    ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)) nd) (by omega)
  have nEF : ({u}+{v}+E+F : Multiset (Fin n)).Nodup := by
    apply Multiset.nodup_of_le (Multiset.le_add_right _ ((X : Multiset (Fin n))+(Y : Multiset (Fin n))))
    convert nd using 1; ac_rfl
  obtain ⟨B,lb,eb⟩ := read_two_routes u v E F nEF (by omega)
  refine ⟨A ::ₘ B ::ₘ P,(decomposes_iff_covered _).mpr ?_,?_⟩
  · convert full using 1; simp only [covered,cons_bind,ea,eb,Bool.false_eq_true,if_false]; ac_rfl
  · simp only [lengths,map_cons] at len ⊢; rw [len,show A.length=t by omega,show B.length=m by omega]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

def pins3 (u x y z : V) : Multiset (Sym2 V) := {s(u,x)}+{s(u,y)}+{s(u,z)}

theorem slide_three_pins (P : Family V) (u v x y z : V) (tail : Multiset (Sym2 V))
    (pack : covered P + (pins3 u x y z + tail) ∈ offMatch V)
    (tail_u : ∀ t, s(u,t) ∈ tail → t=v)
    (gap : (leaveEnds (pins3 u x y z+tail)).count v < (leaveEnds (pins3 u x y z+tail)).count u) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      ((covered Q + ({s(u,x)}+{s(v,y)}+{s(v,z)}+tail) ∈ offMatch V) ∨
       (covered Q + ({s(v,x)}+{s(u,y)}+{s(v,z)}+tail) ∈ offMatch V) ∨
       (covered Q + ({s(v,x)}+{s(v,y)}+{s(u,z)}+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨Q,R,w,s,ws,ow,os,hD,len,full,_⟩ := transfer_incident_pair P _ pack u v gap
  have options (i : V) (out : Outside u v i) (h : s(u,i) ∈ pins3 u x y z+tail) :
      i=x ∨ i=y ∨ i=z := by
    rcases mem_add.mp h with h|h
    · simpa [pins3,or_assoc,out.1] using h
    · exact False.elim (out.2 (tail_u i h))
  have wopt := options w ow (hD ▸ mem_cons_self ..)
  have sopt := options s os (hD ▸ mem_cons_of_mem (mem_cons_self ..))
  have rest (i : V) (eq : pins3 u x y z = {s(u,w)}+{s(u,s)}+{s(u,i)}) : R = {s(u,i)}+tail := by
    rw [eq] at hD
    apply add_left_cancel (a := ({s(u,w)}+{s(u,s)} : Multiset (Sym2 V)))
    rw [← add_assoc,hD,←singleton_add,←singleton_add]; ac_rfl
  refine ⟨Q,len,?_⟩
  rcases wopt with rfl|rfl|rfl <;> rcases sopt with rfl|rfl|rfl
  all_goals first
    | contradiction
    | (left; rw [rest x (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)
    | (right; left; rw [rest y (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)
    | (right; right; rw [rest z (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem count_route (u v w : V) (X : List V) :
    (leaveEnds (route u X v)).count w =
      (if w=u then 1 else 0)+(if w=v then 1 else 0)+2*(X : Multiset V).count w := by
  rw [route_ends]; simp only [count_cons,count_add]; split_ifs <;> omega

theorem root_free (w t : V) (X : List V) (ne : w ≠ t) (off : w ∉ X) :
    (leaveEnds (rootOf t X)).count w = 0 := by
  cases X with
  | nil => simp [rootOf,leaveEnds]
  | cons a A =>
    simp only [List.mem_cons,not_or] at off
    rw [rootOf,count_route]
    simp [off.1,off.2,ne]

theorem slide_with_tail [Fintype V] (P : Family V) (u x i j k : V) (D : Multiset (Sym2 V))
    (ne : u ≠ x) (off : x ≠ i ∧ x ≠ j ∧ x ≠ k)
    (du : (leaveEnds D).count u=0) (dx : (leaveEnds D).count x=1)
    (pack : covered P + (pins3 u i j k + ({s(u,x)} + D)) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      ((covered Q + ({s(u,i)}+{s(x,j)}+{s(x,k)}+({s(u,x)}+D)) ∈ offMatch V) ∨
       (covered Q + ({s(x,i)}+{s(u,j)}+{s(x,k)}+({s(u,x)}+D)) ∈ offMatch V) ∨
       (covered Q + ({s(x,i)}+{s(x,j)}+{s(u,k)}+({s(u,x)}+D)) ∈ offMatch V)) := by
  apply slide_three_pins P u x i j k _ pack
  · intro t h
    rcases mem_add.mp h with eq|m
    · simp at eq; grind
    · have mem : u ∈ leaveEnds D := mem_bind.mpr ⟨_,m,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
      exact False.elim ((count_pos.mpr mem).ne' du)
  · have pin (w a b : V) : (leaveEnds ({s(a,b)} : Multiset (Sym2 V))).count w =
        (if w=a then 1 else 0)+(if w=b then 1 else 0) := by
      simpa [route] using count_route a b w []
    have add (w : V) (A B : Multiset (Sym2 V)) :
        (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by
      simp [leaveEnds,add_bind]
    simp only [pins3,add,pin,ne,ne.symm,off.1,off.2.1,off.2.2,if_false,if_true,du,dx]
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem slide_four_paths {n p q e f : ℕ} (r : Multiset ℕ) (lo : 2 ≤ e)
    (H : JunctionShape (n := n) false r p q e f) :
    JunctionShape (n := n) false r (p+1) q (e-1) f ∨ JunctionShape (n := n) false r p (q+1) (e-1) f ∨
      JunctionShape (n := n) false r p q (e-1) (f+1) := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,lp,nd,lX,lY,lE,lF,pack⟩ := H
  obtain ⟨x,D,rfl⟩ := List.exists_cons_of_ne_nil (show E ≠ [] by rintro rfl; simp at lE; omega)
  let U : Multiset (Fin n) := {u}+{v}+X+Y+(x :: D : List (Fin n))+F
  have ndU : U.Nodup := nd
  have fresh : (u :: v :: x :: (X++Y++D++F)).Nodup := by
    change (((u :: v :: x :: (X++Y++D++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert ndU using 1; simp only [U,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at fresh
  have ux : u ≠ x := by tauto
  have off (A : List (Fin n)) (no : x ∉ A) : x ≠ A.headD v := by
    cases A with
    | nil => simpa using (show x ≠ v by grind)
    | cons a L => simp at no ⊢; tauto
  let tail := rootOf v X + rootOf v Y + rootOf v F + route x D v
  have add (w : Fin n) (A B : Multiset (Sym2 (Fin n))) :
      (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by simp [leaveEnds,add_bind]
  have dt (w : Fin n) (wne : w ≠ v) (wX : w ∉ X) (wY : w ∉ Y) (wF : w ∉ F) (wD : w ∉ D) :
      (leaveEnds tail).count w = if w=x then 1 else 0 := by
    simp [tail,add,root_free w v X wne wX,root_free w v Y wne wY,root_free w v F wne wF,
      count_route,wD,wne]
  have row : covered P + (pins3 u (X.headD v) (Y.headD v) (F.headD v) + ({s(u,x)}+tail)) ∈ offMatch (Fin n) := by
    convert pack using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
    rw [arm_eq u v X,arm_eq u v Y,arm_eq u v F]
    unfold pins3 tail; ac_rfl
  obtain ⟨Q,lQ,h|h|h⟩ := slide_with_tail P u x _ _ _ tail ux
    ⟨off X (by tauto),off Y (by tauto),off F (by tauto)⟩
    (by rw [dt u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg ux])
    (by rw [dt x (by grind) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl]) row
  · left
    refine ⟨Q,x,v,u::X,Y,D,F,lQ.trans lp,?_,by simp [←lX],lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq u v X,arm_eq x v Y,arm_eq x v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · right; left
    refine ⟨Q,x,v,X,u::Y,D,F,lQ.trans lp,?_,lX,by simp [←lY],by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq x v X,arm_eq u v Y,arm_eq x v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · right; right
    refine ⟨Q,x,v,X,Y,D,u::F,lQ.trans lp,?_,lX,lY,by simp at lE; omega,by simp [←lF],?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq x v X,arm_eq x v Y,arm_eq u v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem cons_step {V} (u a v : V) (I : List V) :
    route u (a::I) v = {s(u,a)}+route a I v := by rw [route,singleton_add]

private theorem loop_tips {V} (u a b : V) (I : List V) :
    route u (a :: (I++[b])) u = {s(u,a)}+{s(u,b)}+route a I b := by
  rw [route,route_split a b u I [],route,←singleton_add,Sym2.eq_swap (a := b) (b := u)]; ac_rfl

theorem slide_two_loops {n p q e f : ℕ} (r : Multiset ℕ) (p3 : 3 ≤ p) (lo : 2 ≤ e)
    (H : JunctionShape (n := n) true r p q e f) :
    JunctionShape (n := n) true r (p+1) q (e-1) f ∨ JunctionShape (n := n) true r p q (e-1) (f+1) := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,lp,nd,lX,lY,lE,lF,pack⟩ := H
  obtain ⟨x,D,rfl⟩ := List.exists_cons_of_ne_nil (show E ≠ [] by rintro rfl; simp at lE; omega)
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show X ≠ [] by rintro rfl; simp at lX; omega)
  obtain ⟨b,M,hM⟩ := List.exists_cons_of_ne_nil (show K.reverse ≠ [] by simp; rintro rfl; simp at lX; omega)
  have eqK : K = M.reverse ++ [b] := by simpa using congrArg List.reverse hM
  subst K
  let I := M.reverse
  let U : Multiset (Fin n) := {u}+{v}+(a::(I++[b]) : List (Fin n))+Y+(x::D : List (Fin n))+F
  have ndU : U.Nodup := nd
  have fresh : (u :: v :: x :: a :: b :: (I++Y++D++F)).Nodup := by
    change (((u :: v :: x :: a :: b :: (I++Y++D++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert ndU using 1
    simp only [U,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at fresh
  let tail := route a I b + route v Y v + rootOf v F + route x D v
  have add (w : Fin n) (A B : Multiset (Sym2 (Fin n))) :
      (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by simp [leaveEnds,add_bind]
  have dt (w : Fin n) (wne : w ≠ v) (wa : w≠a) (wb : w≠b) (wI : w ∉ I) (wY : w ∉ Y)
      (wF : w ∉ F) (wD : w ∉ D) : (leaveEnds tail).count w = if w=x then 1 else 0 := by
    simp [tail,add,root_free w v F wne wF,count_route,wD,wne,wI,wa,wb,wY]
  have row : covered P + (pins3 u a b (F.headD v) + ({s(u,x)}+tail)) ∈ offMatch (Fin n) := by
    convert pack using 1; simp only [if_true,cons_step u x v D]
    rw [loop_tips,arm_eq u v F]
    unfold pins3 tail I; ac_rfl
  have helper (L : List (Fin n)) (off : x ∉ L) (ne : x ≠ v) : x ≠ L.headD v := by
    cases L with
    | nil => exact ne
    | cons b B => simp at off ⊢; tauto
  have no : x ≠ F.headD v := helper _ (by tauto) (by grind)
  obtain ⟨Q,lQ,h|h|h⟩ := slide_with_tail P u x _ _ _ tail (by tauto) ⟨by tauto,by tauto,no⟩
    (by rw [dt u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg (by tauto)])
    (by rw [dt x (by grind) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl]) row
  · left
    refine ⟨Q,x,v,u::a::(I++[b]),Y,D,F,lQ.trans lp,?_,by simp [I] at lX ⊢; omega,lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1
      simp only [if_true,cons_step x u x,cons_step u a x]
      rw [route_split a b x I [],show route b [] x = {s(b,x)} from rfl,arm_eq x v F,Sym2.eq_swap (a := b) (b := x),Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · left
    refine ⟨Q,x,v,a::(I++[b,u]),Y,D,F,lQ.trans lp,?_,by simp [I] at lX ⊢; omega,lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1
      simp only [U,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · convert h using 1
      simp only [if_true,cons_step x a x]
      rw [route_split a b x I [u],cons_step b u x [],show route u [] x = {s(u,x)} from rfl,arm_eq x v F,Sym2.eq_swap (a := b) (b := u)]
      unfold tail; ac_rfl
  · right
    refine ⟨Q,x,v,a::(I++[b]),Y,D,u::F,lQ.trans lp,?_,lX,lY,by simp at lE; omega,by simp [←lF],?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [if_true,cons_step x u v F]
      rw [loop_tips,arm_eq u v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem endpoint_mem {a b : V} {E : Multiset (Sym2 V)} (h : s(a,b) ∈ E) :
    a ∈ leaveEnds E := mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩

omit [DecidableEq V] [Fintype V] in
private theorem saturated_component (D R : Multiset (Sym2 V))
    (connected : ActiveConnected (D+R)) (u : V) (active : u ∈ leaveEnds D)
    (off : ∀ x ∈ leaveEnds D, x ∉ leaveEnds R) : R = 0 := by
  by_contra nz
  obtain ⟨e,he⟩ := exists_mem_of_ne_zero nz
  induction e using Sym2.ind with
  | h x y =>
    have touch := endpoint_mem he
    have active' {z : V} : z ∈ leaveEnds D ∨ z ∈ leaveEnds R → z ∈ leaveEnds (D+R) := by
      simpa only [leaveEnds,add_bind,mem_add] using (id : _ → _)
    have path := connected u (active' (.inl active)) x (active' (.inr touch))
    have lift {a b} (h : leavePath (D+R) a b) : a ∈ leaveEnds D ↔ b ∈ leaveEnds D := by
      induction h with
      | rel a b m =>
        rcases mem_add.mp m with d|r
        · exact iff_of_true (endpoint_mem d) (endpoint_mem (Sym2.eq_swap ▸ d))
        · exact iff_of_false (fun h => off _ h (endpoint_mem r)) (fun h => off _ h (endpoint_mem (Sym2.eq_swap ▸ r)))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact off x ((lift path).mp active) touch

theorem two_junction_cycle_partition (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V)
    (conn : ActiveConnected E) (u v : V) (_ne : u ≠ v)
    (du : (leaveEnds E).count u=4) (dv : (leaveEnds E).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds E).count x=0 ∨ (leaveEnds E).count x=2) :
    (∃ A B : SimpleGraph.Cycle (completeGraph V), (A.edges : Multiset _) + (B.edges : Multiset _) = E ∧
      u ∈ A.walk.support ∧ u ∈ B.walk.support ∧ v ∈ A.walk.support ∧ v ∈ B.walk.support) ∨
    (∃ A B C : SimpleGraph.Cycle (completeGraph V),
      (A.edges : Multiset _) + (B.edges : Multiset _) + (C.edges : Multiset _) = E ∧
      u ∈ A.walk.support ∧ v ∈ A.walk.support ∧ u ∈ B.walk.support ∧ v ∉ B.walk.support ∧
      v ∈ C.walk.support ∧ u ∉ C.walk.support) := by
  classical
  have ev (x : V) : (leaveEnds E).count x % 2 = 0 := by
    by_cases a : x=u
    · subst x; omega
    by_cases b : x=v
    · subst x; omega
    have := other x a b; omega
  obtain ⟨cycles,full⟩ := partition_even_leave E sub ev
  obtain ⟨A,P,rfl,ua⟩ := take_active cycles u (by rw [full]; omega)
  have h := congrArg (fun F => (leaveEnds F).count u) full
  simp only [ends_covered_cons,if_pos ua] at h
  obtain ⟨B,R,rfl,ub⟩ := take_active P u (by omega)
  let D := (A.edges : Multiset (Sym2 V)) + (B.edges : Multiset _)
  have eq : D + covered R = E := by
    simpa only [D,covered,cons_bind,add_assoc] using full
  have dd (x : V) : (leaveEnds D).count x = (if x ∈ A.walk.support then 2 else 0) +
      (if x ∈ B.walk.support then 2 else 0) := by
    simp only [D,leaveEnds,add_bind,count_add]
    exact congrArg₂ (· + ·) ((cycle_degrees A).2 x) ((cycle_degrees B).2 x)
  have counts (x : V) : (leaveEnds D).count x + (leaveEnds (covered R)).count x = (leaveEnds E).count x := by
    simpa only [leaveEnds,add_bind,count_add] using congrArg (fun F => (leaveEnds F).count x) eq
  have au : u ∈ leaveEnds D := count_pos.mp (by rw [dd]; simp [ua,ub])
  have zd : (leaveEnds (covered R)).count u = 0 := by
    have row := counts u; rw [dd,if_pos ua,if_pos ub] at row; omega
  have complete (vv : v ∈ leaveEnds D → (leaveEnds (covered R)).count v=0) : covered R = 0 := by
    apply saturated_component D _ (eq ▸ conn) u au
    intro x hx
    apply count_eq_zero.mp
    by_cases xu : x=u
    · simpa [xu] using zd
    by_cases xv : x=v
    · subst x; exact vv hx
    have pos := count_pos.mpr hx
    have row := counts x
    have limit := other x xu xv
    rw [dd] at row pos; split_ifs at pos row <;> omega
  have cross {J K : SimpleGraph.Cycle (completeGraph V)} (uj : u ∈ J.walk.support) (uk : u ∈ K.walk.support)
      (vj : v ∈ J.walk.support) (vk : v ∉ K.walk.support)
      (equ : (J.edges : Multiset _) + (K.edges : Multiset _) + covered R = E) :
      ∃ C : SimpleGraph.Cycle (completeGraph V),
        (J.edges : Multiset _) + (K.edges : Multiset _) + (C.edges : Multiset _) = E ∧
        v ∈ C.walk.support ∧ u ∉ C.walk.support := by
    have cnt (x : V) : ((if x ∈ J.walk.support then 2 else 0) + (if x ∈ K.walk.support then 2 else 0)) +
        (leaveEnds (covered R)).count x = (leaveEnds E).count x := by
      have row := congrArg (fun F => (leaveEnds F).count x) equ
      simp only [leaveEnds,add_bind,count_add] at row
      rw [←(cycle_degrees J).2,←(cycle_degrees K).2]
      exact row
    have row := cnt v
    simp only [if_pos vj,if_neg vk] at row
    obtain ⟨C,S,rfl,vc⟩ := take_active R v (by omega)
    let D' := (J.edges : Multiset _) + (K.edges : Multiset _) + (C.edges : Multiset (Sym2 V))
    have eq' : D' + covered S = E := by simpa only [D',covered,cons_bind,add_assoc] using equ
    have deg (x : V) : (leaveEnds D').count x = (if x ∈ J.walk.support then 2 else 0) +
        (if x ∈ K.walk.support then 2 else 0) + (if x ∈ C.walk.support then 2 else 0) := by
      simp only [D',leaveEnds,add_bind,count_add]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((cycle_degrees J).2 x) ((cycle_degrees K).2 x)) ((cycle_degrees C).2 x)
    have ecount (x : V) : (leaveEnds D').count x + (leaveEnds (covered S)).count x = (leaveEnds E).count x := by
      simpa only [leaveEnds,add_bind,count_add] using congrArg (fun F => (leaveEnds F).count x) eq'
    have no := saturated_component D' (covered S) (eq' ▸ conn) u
      (count_pos.mp (by rw [deg]; simp [uj,uk])) (by
        intro x hx
        apply count_eq_zero.mp
        have h := ecount x
        by_cases xu : x=u
        · subst x; rw [deg,if_pos uj,if_pos uk] at h; omega
        by_cases xv : x=v
        · subst x; rw [deg,if_pos vj,if_neg vk,if_pos vc] at h; omega
        have small := other x xu xv
        have active := count_pos.mpr hx
        rw [deg] at active h; split_ifs at active h <;> omega)
    refine ⟨C,by simpa only [no,add_zero,D'] using eq',vc,?_⟩
    intro hC; have hu := ecount u; rw [deg,if_pos uj,if_pos uk,if_pos hC] at hu; omega
  by_cases va : v ∈ A.walk.support
  · by_cases vb : v ∈ B.walk.support
    · have zero := complete (fun _ => by have h := counts v; rw [dd,if_pos va,if_pos vb] at h; omega)
      exact Or.inl ⟨A,B,by simpa only [zero,add_zero,D] using eq,ua,ub,va,vb⟩
    · obtain ⟨C,c,vc,uc⟩ := cross ua ub va vb eq
      exact Or.inr ⟨A,B,C,c,ua,va,ub,vb,vc,uc⟩
  · by_cases vb : v ∈ B.walk.support
    · obtain ⟨C,c,vc,uc⟩ := cross ub ua vb va (by simpa only [D,add_comm (A.edges : Multiset (Sym2 V)) (B.edges : Multiset (Sym2 V))] using eq)
      exact Or.inr ⟨B,A,C,c,ub,vb,ua,va,vc,uc⟩
    · have zdv : (leaveEnds D).count v = 0 := by simp [dd,va,vb]
      have zero := complete (fun h => by have := count_pos.mpr h; omega)
      have h := counts v; rw [zdv,zero,show leaveEnds (0 : Multiset (Sym2 V)) = 0 from rfl,count_zero,dv] at h; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem split_cycle_paths {n : ℕ} (A : KCycle n) (u v : Fin n) (ne : u ≠ v)
    (ua : u ∈ A.walk.support) (va : v ∈ A.walk.support) :
    ∃ I J, (A.edges : Multiset _) = route u I v + route u J v := by
  obtain ⟨W,_,_,_,eq,m⟩ := read_polygon A u ua
  have vw := (List.mem_cons.mp ((m v).mpr va)).resolve_left ne.symm
  obtain ⟨I,R,rfl⟩ := List.append_of_mem vw
  exact ⟨I,R.reverse,by rw [eq,route_split,route_reverse]⟩

private theorem arm_counts {n : ℕ} (u v x : Fin n) (I : List (Fin n)) :
    (leaveEnds (route u I v)).count x =
      (if x=u then 1 else 0)+(if x=v then 1 else 0)+2*(I : Multiset (Fin n)).count x := by
  rw [route_ends]
  simp only [count_cons,count_add]
  split_ifs <;> omega

private theorem read_junction_words {n : ℕ} (P : Family (Fin n)) (D : Multiset (Sym2 (Fin n)))
    (pack : covered P+D ∈ offMatch (Fin n)) (u v : Fin n) (ne : u ≠ v)
    (du : (leaveEnds D).count u=4) (dv : (leaveEnds D).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds D).count x=0 ∨ (leaveEnds D).count x=2)
    (loop : Bool) (X Y E F : List (Fin n))
    (eq : D = route u X (if loop then u else v) + route (if loop then v else u) Y v +
      (route u E v + route u F v)) :
    JunctionShape loop (lengths P) (X.length+1) (Y.length+1) (E.length+1) (F.length+1) (n := n) := by
  refine ⟨P,u,v,X,Y,E,F,rfl,?_,rfl,rfl,rfl,rfl,eq ▸ pack⟩
  apply nodup_iff_count_le_one.mpr
  intro x
  have d : (leaveEnds D).count x =
      ((leaveEnds (route u X (if loop then u else v))).count x +
        (leaveEnds (route (if loop then v else u) Y v)).count x) +
      ((leaveEnds (route u E v)).count x + (leaveEnds (route u F v)).count x) := by
    simp only [eq,leaveEnds,add_bind,count_add]
  simp only [count_add,count_singleton]
  simp only [arm_counts] at d
  by_cases xu : x=u
  · subst x; cases loop <;> simp [ne] at d ⊢ <;> omega
  by_cases xv : x=v
  · subst x; cases loop <;> simp [ne.symm] at d ⊢ <;> omega
  · have := other x xu xv
    cases loop <;> simp [xu,xv] at d ⊢ <;> omega

theorem read_two_junctions {n : ℕ} (P : Family (Fin n)) (D : Multiset (Sym2 (Fin n)))
    (pack : covered P+D ∈ offMatch (Fin n)) (u v : Fin n) (ne : u ≠ v)
    (conn : ActiveConnected D) (du : (leaveEnds D).count u=4) (dv : (leaveEnds D).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds D).count x=0 ∨ (leaveEnds D).count x=2) :
    ∃ loop p q e f, JunctionShape (n := n) loop (lengths P) p q e f ∧
      (loop=true → 3 ≤ p ∧ 3 ≤ q) := by
  have sub : D ≤ allEdges (Fin n) := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  rcases two_junction_cycle_partition D sub conn u v ne du dv other with
    ⟨A,B,eq,ua,ub,va,vb⟩|⟨A,B,C,eq,ua,va,ub,_,vc,_⟩
  · obtain ⟨I,J,a⟩ := split_cycle_paths A u v ne ua va
    obtain ⟨E,F,b⟩ := split_cycle_paths B u v ne ub vb
    exact ⟨false,_,_,_,_,read_junction_words P D pack u v ne du dv other false I J E F
      (by simpa only [a,b,Bool.false_eq_true,if_false] using eq.symm),by simp⟩
  · obtain ⟨E,F,a⟩ := split_cycle_paths A u v ne ua va
    obtain ⟨I,_,il,_,b,_⟩ := read_polygon B u ub
    obtain ⟨J,_,jl,_,c,_⟩ := read_polygon C v vc
    refine ⟨true,_,_,_,_,read_junction_words P D pack u v ne du dv other true I J E F ?_,by omega⟩
    rw [←eq,a,b,c]; simp only [if_true]; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem flip_loops {n p q e f : ℕ} {r : Multiset ℕ}
    (H : JunctionShape (n := n) true r p q e f) : JunctionShape (n := n) true r q p e f := by
  obtain ⟨P,u,v,X,Y,E,F,l,nd,lX,lY,lE,lF,full⟩ := H
  refine ⟨P,v,u,Y,X,E.reverse,F.reverse,l,?_,lY,lX,by simpa using lE,by simpa using lF,?_⟩
  · convert nd using 1; simp only [Multiset.coe_reverse]; ac_rfl
  · convert full using 1; simp only [if_true,route_reverse]; ac_rfl

private theorem flip_links {n p q e f : ℕ} {r : Multiset ℕ}
    (H : JunctionShape (n := n) true r p q e f) : JunctionShape (n := n) true r p q f e := by
  obtain ⟨P,u,v,X,Y,E,F,l,nd,lX,lY,lE,lF,full⟩ := H
  refine ⟨P,u,v,X,Y,F,E,l,?_,lX,lY,lF,lE,?_⟩
  · convert nd using 1; ac_rfl
  · convert full using 1; ac_rfl

private theorem junction_moves {n m t : ℕ} (r : Multiset ℕ) (ht : 6 ≤ t) (order : t ≤ m) :
    JunctionMoves m t (Realizes n (t ::ₘ m ::ₘ r)) (ParallelPaths (n := n) r)
      (fun p q e f => 3 ≤ p ∧ 3 ≤ q ∧ JunctionShape (n := n) true r p q e f) := by
  constructor
  · intro p q e f h small large; exact read_parallel h small large (by omega) (by omega)
  · intro p q e f lo h
    rcases slide_four_paths r lo (parallel_iff_shape.mp h) with x|x|x
    · exact .inl (parallel_iff_shape.mpr x)
    · exact .inr (.inl (parallel_iff_shape.mpr x))
    · exact .inr (.inr (parallel_iff_shape.mpr x))
  · rintro p q e f lo ⟨pl,ql,h⟩
    rcases slide_two_loops r pl lo h with x|x
    · exact .inl ⟨by omega,ql,x⟩
    · exact .inr ⟨pl,ql,x⟩
  · rintro p q e f ⟨pl,ql,h⟩; exact ⟨ql,pl,flip_loops h⟩
  · rintro p q e f ⟨pl,ql,h⟩; exact ⟨pl,ql,flip_links h⟩
  · intro a b c d e f pa pb pc pd c1 c2 small large h
    rcases cut_junction_shape false r pa pb pc pd (.inr ⟨c1,c2⟩) (.inl rfl) small large ht order
      (parallel_iff_shape.mp h) with win|next
    · exact .inl win
    · exact .inr ⟨by omega,by omega,next⟩
  · rintro a b c d e f pa pb pc pd small large ⟨pl,ql,h⟩
    rcases cut_junction_shape true r pa pb pc pd (.inl rfl) (.inr ⟨pl,ql⟩) small large ht order h with win|next
    · exact .inl win
    · exact .inr (parallel_iff_shape.mpr next)

theorem complete_parallel_shape {n m t p q e f : ℕ} {r : Multiset ℕ} (ht : 6 ≤ t) (order : t ≤ m)
    (H : JunctionShape (n := n) false r p q e f) (total : p+q+e+f=t+m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have pos : 0<p ∧ 0<q ∧ 0<e ∧ 0<f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lx,ly,le,lf,_⟩ := H
    omega
  exact finish_four_paths (junction_moves r ht order) ht order p q e f (parallel_iff_shape.mpr H) pos total

private theorem route_count_edges {V} (u v : V) (X : List V) : (route u X v).card = X.length+1 := by
  induction X generalizing u with
  | nil => simp [route]
  | cons a X ih => simp [route,ih]

theorem two_junction_completion : TwoJunctionCompletion := by
  intro n m t P D u v pack size ht order _ conn ne du dv other
  obtain ⟨loop,p,q,e,f,h,lo⟩ := read_two_junctions P D pack u v ne conn du dv other
  -- The readout uses the original leave. The new packing witnessed by a
  -- shape may differ, but its length list fixes its total edge count.
  have hsize : p+q+e+f=t+m := by
    obtain ⟨Q,i,j,X,Y,E,F,len,_,lx,ly,le,lf,full⟩ := h
    have card_covered (C : Family (Fin n)) : (covered C).card = (lengths C).sum := by
      induction C using Multiset.induction_on with
      | empty => simp [covered,lengths]
      | cons A C ih =>
        change ((A ::ₘ C).bind _).card = ((A ::ₘ C).map _).sum
        rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
        exact congrArg (A.length+·) ih
    have equal := (off_card full).trans (off_card pack).symm
    simp only [card_add,route_count_edges,card_covered,len] at equal
    omega
  have pos : 0<p ∧ 0<q ∧ 0<e ∧ 0<f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lx,ly,le,lf,_⟩ := h
    omega
  have moves := junction_moves (n := n) (lengths P) ht order
  cases loop
  · exact finish_four_paths moves ht order p q e f (parallel_iff_shape.mpr h) pos hsize
  · obtain ⟨pl,ql⟩ := lo rfl
    exact finish_two_loops moves ht order p q e f ⟨pl,ql,h⟩ (by omega) hsize

end EvenJoinProof.AlspachSwitch

theorem EvenJoinProof.AlspachTransfer.join_of_one_junction (one : EvenJoinProof.AlspachTransfer.OneJunctionCompletion) :
    EvenJoinProof.AlspachTransfer.JoinStatement :=
  EvenJoinProof.AlspachTransfer.join_of_terminal_completions one EvenJoinProof.AlspachSwitch.two_junction_completion

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def MarkedRing {n : ℕ} (r : Multiset ℕ) (v : Fin n) (rows : List (ChainLink (Fin n))) (Z W : List (Fin n)) : Prop :=
  ∃ P : Family (Fin n), lengths P=r ∧ ({v}+chainVertices rows+Z+W).Nodup ∧
    covered P+(route (chainStart v rows) Z v+route (chainStart v rows) W v+chainLinks v rows) ∈ offMatch (Fin n)

theorem close_fitting_chain {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (src : ChainPacking r v rows X Y 0) (ne : rows ≠ [])
    (total : (X.length+1)+(Y.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length=t+m)
    (fitR : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (fitB : (chainColorWord ChainLink.blue rows).length+2 ≤ m)
    (ht : 6 ≤ t) (order : t ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) ∨ ∃ Z W : List (Fin n), MarkedRing r v rows Z W ∧
      Z.length+W.length=X.length+Y.length := by
  classical
  obtain ⟨P,len,px,py,nd,pack⟩ := src
  simp only [spareVertices,zero_bind,add_zero] at nd
  obtain ⟨E,F,red,blue,links⟩ := chain_corridor v rows ne
  let u := chainStart v rows
  have bounds (I : List (Fin n)) (h : ((u::I : List _) : Multiset (Fin n)) ≤ chainVertices rows) :
      ({u}+{v}+X+Y+I : Multiset (Fin n)).Nodup := by
    apply Multiset.nodup_of_le _ nd
    calc {u}+{v}+X+Y+I = {v} + ((u::I : List _) : Multiset (Fin n)) + X + Y := by
            rw [←Multiset.cons_coe,←singleton_add]; ac_rfl
         _ ≤ _ := by gcongr
  have pair := chain_words_sub rows
  rw [red,blue] at pair
  rw [red,blue] at total; rw [red] at fitR; rw [blue] at fitB
  simp only [List.length_cons] at total fitR fitB
  have full : covered P+(route u X u+route v Y v+(route u E v+route u F v)) ∈ offMatch (Fin n) := by
    simpa only [links,covered,zero_bind,add_zero,u] using pack
  obtain win|⟨Q,Z,W,lQ,vertices,out⟩ := close_end_loops P u v X Y E F (bounds E pair.1) (bounds F pair.2)
    px py ht order (by omega) (by omega) total full
  · exact .inl (len ▸ win)
  · refine .inr ⟨Z,W,⟨Q,lQ.trans len,?_,by simpa only [links,u] using out⟩,?_⟩
    · rw [add_assoc _ (Z : Multiset (Fin n)) (W : Multiset (Fin n)),vertices,←add_assoc]; exact nd
    · simpa only [card_add,coe_card] using congrArg Multiset.card vertices

theorem read_base_ring {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (row : ChainLink (Fin n))
    (Z W : List (Fin n)) (src : MarkedRing r v [row] Z W)
    (total : (Z.length+1)+(W.length+1)+(row.red.length+1)+(row.blue.length+1)=t+m)
    (ht : 6 ≤ t) (order : t ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  obtain ⟨P,len,nd,pack⟩ := src
  have shape : JunctionShape (n := n) false r (Z.length+1) (W.length+1) (row.red.length+1) (row.blue.length+1) := by
    refine ⟨P,row.root,v,Z,W,row.red,row.blue,len,?_,rfl,rfl,rfl,rfl,?_⟩
    · simp only [chainVertices,add_zero] at nd
      convert nd using 1; ac_rfl
    · simpa only [chainStart,chainLinks,add_zero,Bool.false_eq_true,if_false] using pack
  exact complete_parallel_shape ht order shape total

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

private def splitPins : Multiset (Sym2 (Fin 6)) := {s(0,2)}+{s(0,3)}+{s(0,4)}+{s(0,5)}

theorem split_ring_arms {V} [DecidableEq V] [Fintype V] (P : Family V) (u x v w : V)
    (A B C D : List V) (tail : Multiset (Sym2 V))
    (ux : u≠x) (rv : Outside u x v) (rw' : Outside u x w)
    (fresh : ∀ z ∈ A++B++C++D, Outside u x z)
    (ru : u ∉ leaveEnds tail) (rx : x ∉ leaveEnds tail)
    (pack : covered P+(route u A v+route u B v+route u C w+route u D w+tail) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      ((covered Q+(route x A v+route x B v+route u C w+route u D w+tail) ∈ offMatch V) ∨
       (covered Q+(route x A v+route u B v+route x C w+route u D w+tail) ∈ offMatch V) ∨
       (covered Q+(route x A v+route u B v+route u C w+route x D w+tail) ∈ offMatch V)) := by
  classical
  let p := A.headD v
  let q := B.headD v
  let r := C.headD w
  let s := D.headD w
  let core : Multiset (Sym2 V) := {s(u,p)}+{s(u,q)}+{s(u,r)}+{s(u,s)}
  let rest := rootOf v A+rootOf v B+rootOf w C+rootOf w D+tail
  have total : covered P+(core+rest) ∈ offMatch V := by
    convert pack using 1; rw [arm_eq u v A,arm_eq u v B,arm_eq u w C,arm_eq u w D]; unfold core rest p q r s; ac_rfl
  have sub : core ≤ allEdges V := ((Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)).trans (FullOff.le total)
  have nd := Multiset.nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have pair : [p,q,r,s].Nodup := by
    have no : [s(u,p),s(u,q),s(u,r),s(u,s)].Nodup := by
      change (([s(u,p),s(u,q),s(u,r),s(u,s)] : List (Sym2 V)) : Multiset (Sym2 V)).Nodup
      convert nd using 1
      simp only [core,←Multiset.cons_coe,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    exact List.Nodup.of_map (fun z => s(u,z)) no
  have head (L : List V) (t : V) (ot : Outside u x t) (ol : ∀ z ∈ L, Outside u x z) :
      Outside u x (L.headD t) := by cases L with | nil => exact ot | cons z Z => exact ol z (by simp)
  have pp := head A v rv (fun z h => fresh z (by simp [h]))
  have pq := head B v rv (fun z h => fresh z (by simp [h]))
  have pr := head C w rw' (fun z h => fresh z (by simp [h]))
  have ps := head D w rw' (fun z h => fresh z (by simp [h]))
  have names : [u,x,p,q,r,s].Nodup := by
    change Outside u x p at pp; change Outside u x q at pq
    change Outside u x r at pr; change Outside u x s at ps
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true,Outside] at *; tauto
  let g : Fin 6 ↪ V := ⟨[u,x,p,q,r,s].get,names.injective_get⟩
  have roots (t : V) (L : List V) (ot : Outside u x t) (ol : ∀ z ∈ L, Outside u x z) :
      (∀ z, incidence u x z (rootOf t L)=0) ∧ ∀ S, (rootOf t L).map (edgeSwap u x S)=rootOf t L := by
    cases L with
    | nil => simp [rootOf,incidence]
    | cons z L => exact route_avoids_poles L (ol z (by simp)) ot (fun i h => ol i (by simp [h]))
  obtain ⟨a₁,a₂⟩ := roots v A rv (fun z h => fresh z (by simp [h]))
  obtain ⟨b₁,b₂⟩ := roots v B rv (fun z h => fresh z (by simp [h]))
  obtain ⟨c₁,c₂⟩ := roots w C rw' (fun z h => fresh z (by simp [h]))
  obtain ⟨d₁,d₂⟩ := roots w D rw' (fun z h => fresh z (by simp [h]))
  obtain ⟨t₁,t₂⟩ := edges_avoid_poles u x tail ru rx
  have initial : splitPins.map (Sym2.map g)=core := by
    simp only [splitPins,Multiset.map_add,map_singleton,Sym2.map_mk]; rfl
  obtain ⟨z,ne,hit,Q,len,sw⟩ := embedded_switch g 0 1 2 (by decide) splitPins (by decide) rest
    (fun z => by change incidence u x z rest=0; simp [rest,incidence_add,a₁,b₁,c₁,d₁,t₁])
    (fun S => by change rest.map (edgeSwap u x S)=rest; simp [rest,Multiset.map_add,a₂,b₂,c₂,d₂,t₂])
    P (by rwa [initial])
  have possible : z=3 ∨ z=4 ∨ z=5 := by
    have h : ∀ i : Fin 6, i≠2 → incidence 0 1 i splitPins=1 → i=3 ∨ i=4 ∨ i=5 := by decide
    exact h z ne hit
  have put (i j k l : Fin 6) (eq : splitPins.map (pairSwitch 0 1 2 z) =
      {s(i,2)}+{s(j,3)}+{s(k,4)}+{s(l,5)}) :
      covered Q+(route (g i) A v+route (g j) B v+route (g k) C w+route (g l) D w+tail) ∈ offMatch V := by
    rw [eq] at sw
    convert sw using 1; rw [arm_eq (g i) v A,arm_eq (g j) v B,arm_eq (g k) w C,arm_eq (g l) w D]
    simp only [Multiset.map_add,map_singleton,Sym2.map_mk,rest]
    have g2 : g 2=A.headD v := rfl
    have g3 : g 3=B.headD v := rfl
    have g4 : g 4=C.headD w := rfl
    have g5 : g 5=D.headD w := rfl
    rw [g2,g3,g4,g5]; ac_rfl
  refine ⟨Q,len,?_⟩
  rcases possible with rfl|rfl|rfl
  · exact .inl (put 1 1 0 0 (by decide))
  · exact .inr (.inl (put 1 0 1 0 (by decide)))
  · exact .inr (.inr (put 1 0 0 1 (by decide)))

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem split_marked_ring {n : ℕ} {r : Multiset ℕ} (v : Fin n) (row : ChainLink (Fin n))
    (rows : List (ChainLink (Fin n))) (Z W : List (Fin n))
    (src : MarkedRing r v (row::rows) Z W)
    (room : (Z.length+1)+(W.length+1)+(chainColorWord ChainLink.red (row::rows)).length+
      (chainColorWord ChainLink.blue (row::rows)).length ≤ n+1) (long : rows ≠ []) :
    (∃ X Y, ChainPacking r v rows X Y 0) ∨ (∃ A B, MarkedRing r v rows A B) := by
  classical
  obtain ⟨P,len,nd,pack⟩ := src
  let u := row.root
  let w := chainStart v rows
  let U : Multiset (Fin n) := {v}+chainVertices (row::rows)+Z+W
  have ndU : U.Nodup := nd
  have size : U.card < n := by
    have eq := chain_vertex_size (row::rows)
    have pos : 0 < rows.length := List.length_pos_iff.mpr long
    simp only [List.length_cons] at eq
    simp only [U,card_add,coe_card,card_singleton]; omega
  obtain ⟨x,hx⟩ : ∃ x : Fin n, x ∉ U := by
    by_contra! all
    have eq : U.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun z => mem_toFinset.mpr (all z))
    have card := congrArg Finset.card eq
    simp [toFinset_card_of_nodup ndU] at card; omega
  let Verts := ({v}+chainVertices rows : Multiset (Fin n))
  let priv := (Z : Multiset (Fin n))+W+row.red+row.blue
  have eU : U = {u}+(Verts+priv) := by unfold U u Verts priv; rw [chainVertices]; ac_rfl
  have clearU : u ∉ Verts+priv := by
    rw [eU,singleton_add,nodup_cons] at ndU; exact ndU.1
  have clearX : x ∉ {u}+(Verts+priv) := eU ▸ hx
  have wm : w ∈ Verts := chainStart_mem v rows
  have vm : v ∈ Verts := by simp [Verts]
  have ux : u ≠ x := by intro eq; exact clearX (by simp [eq])
  have outside (t : Fin n) (h : t ∈ Verts+priv) : Outside u x t :=
    ⟨fun e => clearU (e ▸ h),fun e => clearX (mem_add.mpr (.inr (e ▸ h)))⟩
  have avoidU : u ∉ leaveEnds (chainLinks v rows) :=
    chain_links_support _ _ _ (fun h => clearU (mem_add.mpr (.inl h)))
  have avoidX : x ∉ leaveEnds (chainLinks v rows) :=
    chain_links_support _ _ _ (fun h => clearX (mem_add.mpr (.inr (mem_add.mpr (.inl h)))))
  obtain ⟨Q,lQ,out⟩ := split_ring_arms P u x v w Z W row.red row.blue _ ux
    (outside _ (mem_add.mpr (.inl vm))) (outside _ (mem_add.mpr (.inl wm)))
    (fun z h => outside z (mem_add.mpr (.inr (by simpa [priv] using h)))) avoidU avoidX (by
      convert pack using 1; simp only [chainStart,chainLinks,u,w]; ac_rfl)
  have fresh : (U+{x}).Nodup := by rw [add_comm,singleton_add,nodup_cons]; exact ⟨hx,nd⟩
  have localLen (K L : List (Fin n)) (i j : Fin n) (iNe : i ≠ j)
      (h : route i K j + route i L j ≤ allEdges (Fin n)) : 2 ≤ (cutWord K i L).length := by
    by_contra! small
    have kl : K=[] ∧ L=[] := by
      simp [cutWord] at small
      exact ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
    obtain ⟨rfl,rfl⟩ := kl
    have nd' := Multiset.nodup_of_le h (completeGraph (Fin n)).edgeFinset.nodup
    simp [route] at nd'
  have sub : route u Z v+route u W v+chainLinks v (row::rows) ≤ allEdges (Fin n) :=
    (Multiset.le_add_left _ _).trans (FullOff.le pack)
  rcases out with h|h|h
  · left
    let X := cutWord row.red u row.blue
    let Y := cutWord Z x W
    have n1 : 2 ≤ X.length := localLen _ _ u w (outside _ (mem_add.mpr (.inl wm))).1.symm (by
      apply le_trans _ sub
      change _ ≤ _ + (_ + _)
      exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _))
    have n2 : 2 ≤ Y.length := by
      have h := localLen Z W u v (outside _ (mem_add.mpr (.inl vm))).1.symm ((Multiset.le_add_right _ _).trans sub)
      simpa [Y,cutWord] using h
    refine ⟨X,Y,Q,lQ.trans len,n1,n2,?_,?_⟩
    · simp only [spareVertices,zero_bind,add_zero,X,Y,coe_cut]
      convert fresh using 1; simp only [U,chainVertices,u]; ac_rfl
    · convert h using 1; simp only [X,Y,covered,zero_bind,add_zero,cut_route,w]; ac_rfl
  · right; refine ⟨cutWord row.red x Z,cutWord row.blue u W,Q,lQ.trans len,?_,?_⟩
    · convert fresh using 1; simp only [U,chainVertices,coe_cut,u]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; unfold w; ac_rfl
  · right; refine ⟨cutWord row.blue x Z,cutWord row.red u W,Q,lQ.trans len,?_,?_⟩
    · convert fresh using 1; simp only [U,chainVertices,coe_cut,u]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; unfold w; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

theorem flower_length_recurrence (m t : ℕ) (ht : 6 ≤ t) (order : t ≤ m)
    (G : Prop) (F : ℕ → Prop)
    (read : F m → G) (read' : F t → G)
    (exchange : ∀ p, F p → F (m+t-p))
    (step : ∀ p i, F p → 3 ≤ p → p < m → 0 < i → i < p → i < t →
      G ∨ F (m-p+2*i)) (p : ℕ) (hp : F p) (lo : 3 ≤ p) (hi : p ≤ m)
    (parity : m % 2 = 1 ∨ t % 2 = 1 ∨ p % 2 = 0) : G := by
  have grow (k : ℕ) (fk : F k) (lk : 3 ≤ k) (hk : k ≤ m) (eq : k % 2 = m % 2) : G := by
    induction d : m-k using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases done : k = m
      · exact read (done ▸ fk)
      obtain yes|next := step k 1 fk lk (by omega) (by omega) (by omega) (by omega)
      · exact yes
      obtain yes|end' := step (m-k+2*1) 2 next (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact yes
      · have k2 : m-(m-k+2*1)+2*2 = k+2 := by omega
        rw [k2] at end'
        exact ih (m-(k+2)) (by omega) (k+2) end' (by omega) (by omega) (by omega) rfl
  by_cases same : p % 2 = m % 2
  · exact grow p hp lo hi same
  have less : p < m := by omega
  by_cases odd : m % 2 = 1
  · obtain yes|next := step p 1 hp lo less (by omega) (by omega) (by omega)
    · exact yes
    · exact grow _ next (by omega) (by omega) (by omega)
  have ot : t % 2 = 1 := by omega
  by_cases done : p = t
  · exact read' (done ▸ hp)
  let i := min p t - 1
  obtain yes|next := step p i hp lo less (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by dsimp [i]; omega)
  · exact yes
  · apply grow _ (exchange _ next) <;> dsimp [i] <;> omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def TwoPetals {n : ℕ} (r : Multiset ℕ) (p q : ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (c : Fin n) (A B : List (Fin n)), lengths P = r ∧
    (c :: (A++B)).Nodup ∧ A.length+1 = p ∧ B.length+1 = q ∧
    covered P + (route c A c + route c B c) ∈ offMatch (Fin n)

private theorem petals_flip {n} {r : Multiset ℕ} {p q} (h : TwoPetals (n := n) r p q) :
    TwoPetals (n := n) r q p := by
  obtain ⟨P,c,A,B,len,nd,sa,sb,full⟩ := h
  exact ⟨P,c,B,A,len,(List.perm_append_comm.cons c).nodup_iff.mp nd,sb,sa,by rwa [add_comm (route c B c)]⟩

private theorem read_petals {n} {r : Multiset ℕ} {p q : ℕ} (h : TwoPetals (n := n) r p q)
    (hp : 3 ≤ p) (hq : 3 ≤ q) : Realizes n (p ::ₘ q ::ₘ r) := by
  obtain ⟨P,c,A,B,len,nd,sa,sb,full⟩ := h
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd
  obtain ⟨C,lc,ec⟩ := realize_polygon c A (List.nodup_cons.mpr ⟨nd.1.1,nd.2.1⟩) (by omega)
  obtain ⟨D,ld,ed⟩ := realize_polygon c B (List.nodup_cons.mpr ⟨nd.1.2,nd.2.2.1⟩) (by omega)
  refine ⟨C ::ₘ D ::ₘ P,(decomposes_iff_covered _).mpr ?_,by simp [lengths] at len ⊢; simp [lc,ld,sa,sb,len]⟩
  simp only [covered,cons_bind] at full ⊢; rw [ec,ed]; convert full using 1; ac_rfl

private def petal {V} (L : List V) (v : V) (R : List V) := L.reverse ++ v :: R

private theorem petal_route {V} (L R : List V) (c v : V) :
    route c (petal L v R) c = route v L c + route v R c := by
  rw [petal,route_split,route_reverse]

private theorem split_petal {V} (A : List V) (i : ℕ) (one : 0 < i) (bound : i ≤ A.length) :
    ∃ (I : List V) (u : V) (K : List V), A = petal I u K ∧ I.length+1 = i ∧ K.length+i = A.length := by
  let k := i-1
  have lt : k < A.length := by dsimp [k]; omega
  refine ⟨(A.take k).reverse,A[k],A.drop (k+1),?_,?_,?_⟩
  · rw [petal,List.reverse_reverse,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  · simp [k]; omega
  · simp [k]; omega

private theorem head_cases {V} (c : V) (L : List V) :
    L.headD c ∈ L ∨ L.headD c = c ∧ L.length = 0 := by
  cases L <;> simp

private theorem reflection {n m t p i} (r : Multiset ℕ) (ht : 6 ≤ t)
    (lp : 3 ≤ p) (pm : p < m) (pt : p ≠ t) (one : 0 < i) (ip : i < p) (it : i < t)
    (src : TwoPetals (n := n) r p (m+t-p)) :
    Realizes n (m ::ₘ t ::ₘ r) ∨ TwoPetals (n := n) r (m-p+2*i) (m+t-(m-p+2*i)) := by
  classical
  obtain ⟨P,c,A,B,len,nd,pa,qb,full⟩ := src
  obtain ⟨I,u,K,ha,li,lk⟩ := split_petal A i one (by omega)
  obtain ⟨J,v,H,hb,lj,lh⟩ := split_petal B (m-p+i) (by omega) (by omega)
  have armSizes : I.length+1=i ∧ K.length+1=p-i ∧ J.length+1=m-p+i ∧ H.length+1=t-i := by omega
  rw [ha,hb,petal_route,petal_route] at full
  rw [ha,hb] at nd
  let verticesAll : Multiset (Fin n) := ↑(c :: (petal I u K ++ petal J v H))
  have validSub (Z R : List (Fin n)) (eq : (Z : Multiset (Fin n)) + R = verticesAll) :
      Z.Nodup := by
    change (Z : Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (t := verticesAll) _ (show verticesAll.Nodup from nd)
    rw [←eq]; exact Multiset.le_add_right _ _

  simp only [petal,List.nodup_cons,List.nodup_append,List.nodup_reverse,List.mem_append,
    List.mem_cons,List.mem_reverse,not_or] at nd
  have disjointHeads {X Y : List (Fin n)}
      (noX : c ∉ X) (noY : c ∉ Y) (sep : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
      (size : X.length ≠ 0 ∨ Y.length ≠ 0) : X.headD c ≠ Y.headD c := by
    have hx := head_cases c X; have hy := head_cases c Y
    grind
  have rootFree {x : Fin n} {X : List (Fin n)} (xc : x ≠ c) (off : x ∉ X) : x ≠ X.headD c := by
    have := head_cases c X; grind
  have names : [u,v,I.headD c,K.headD c,J.headD c,H.headD c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    all_goals first | (apply rootFree <;> grind) | (apply disjointHeads <;> first | omega | grind) | grind
  let f : Fin 6 ↪ Fin n := ⟨[u,v,I.headD c,K.headD c,J.headD c,H.headD c].get,names.injective_get⟩
  obtain ⟨Q,lQ,out⟩ := switch_four_arms f c I K J H
    (show Outside u v c by unfold Outside; grind)
    (show ∀ y ∈ I++K++J++H, Outside u v y by simp only [List.mem_append,Outside]; grind)
    (by exact ⟨rfl,rfl,rfl,rfl⟩) P (by convert full using 1; ac_rfl)
  have endlen : lengths Q = r := lQ.trans len
  have finish (w x : Fin n) (wu : w=u ∨ w=v) (xu : x=u ∨ x=v)
      (h : covered Q + (route w I c + route x K c + route x J c + route w H c) ∈ offMatch (Fin n)) :
      Realizes n (m ::ₘ t ::ₘ r) := by
    have nK : (c :: petal K x J).Nodup := by
      rcases xu with rfl|rfl
      · apply validSub _ (I++v::H); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
      · apply validSub _ (I++u::H); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    have nI : (c :: petal I w H).Nodup := by
      rcases wu with rfl|rfl
      · apply validSub _ (K++v::J); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
      · apply validSub _ (K++u::J); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    have sk : (petal K x J).length+1=m := by simp [petal]; omega
    have si : (petal I w H).length+1=t := by simp [petal]; omega
    obtain ⟨C,sc,ec⟩ := realize_polygon c _ nK (by omega)
    obtain ⟨D,sd,ed⟩ := realize_polygon c _ nI (by omega)
    refine ⟨C ::ₘ D ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · simp only [covered,cons_bind] at h ⊢
      rw [ec,ed,petal_route,petal_route]; convert h using 1; ac_rfl
    · simp [lengths] at endlen ⊢; simp [sc,sd,sk,si,endlen]
  rcases out with h|h|h
  · exact Or.inl (finish v v (.inr rfl) (.inr rfl) h)
  · right
    refine ⟨Q,c,petal I u J,petal K v H,endlen,?_,?_,?_,?_⟩
    · apply validSub _ []; rw [Multiset.coe_nil,add_zero]; simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    · simp [petal]; omega
    · simp [petal]; omega
    · rw [petal_route,petal_route]; convert h using 1; congr 1; change _ = route u I c + route v K c + route u J c + route v H c; ac_rfl
  · exact Or.inl (finish u v (.inl rfl) (.inr rfl) h)

theorem prescribed_flower {n m t p : ℕ} (r : Multiset ℕ) (ht : 6 ≤ t) (tm : t ≤ m)
    (lo : 3 ≤ p) (hi : p ≤ m) (ok : m%2 = 1 ∨ t%2 = 1 ∨ p%2 = 0)
    (h : TwoPetals (n := n) r p (m+t-p)) : Realizes n (m ::ₘ t ::ₘ r) := by
  apply flower_length_recurrence m t ht tm _ (fun k => TwoPetals (n := n) r k (m+t-k)) _ _ _ _ p h lo hi ok
  · intro H; exact read_petals (by simpa using H) (by omega) (by omega)
  · intro H; have out := read_petals H (by omega) (by omega)
    simpa [cons_swap t m] using out
  · intro k H; obtain ⟨P,c,A,B,l,nd,la,lb,e⟩ := H
    by_cases bound : k ≤ m+t
    · have eq : m+t-(m+t-k) = k := by omega
      rw [eq]; exact petals_flip ⟨P,c,A,B,l,nd,la,lb,e⟩
    · omega
  · intro k i H lk km oi ik it
    by_cases done : k=t
    · subst k; left
      have out := read_petals H (by omega) (by omega)
      simpa [cons_swap t m] using out
    · exact reflection r ht lk km done oi ik it H

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem packed_cycle_count {n : ℕ} (P : Family (Fin n)) : (covered P).card=(lengths P).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [covered,lengths]
  | cons A P ih =>
    change ((A ::ₘ P).bind _).card = ((A ::ₘ P).map _).sum
    rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
    exact congrArg (A.length+·) ih

private theorem finishChain_route_size {V} (u v : V) (I : List V) : (route u I v).card=I.length+1 := by
  induction I generalizing u with
  | nil => simp [route]
  | cons a I ih => simp [route,ih]

theorem chain_packing_size {n t m : ℕ} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {X Y : List (Fin n)} {C : Family (Fin n)} (src : ChainPacking r v rows X Y C)
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) :
    (X.length+1)+(Y.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length+(lengths C).sum=t+m := by
  obtain ⟨P,len,_,_,_,full⟩ := src
  have z := off_card full
  simp only [card_add,packed_cycle_count,len,all,finishChain_route_size,chain_edge_size] at z
  omega

theorem ring_packing_size {n t m : ℕ} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {Z W : List (Fin n)} (src : MarkedRing r v rows Z W) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) :
    (Z.length+1)+(W.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length=t+m := by
  obtain ⟨P,len,_,full⟩ := src
  have z := off_card full
  simp only [card_add,packed_cycle_count,len,all,finishChain_route_size,chain_edge_size] at z
  omega

theorem finish_marked_ring {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (Z W : List (Fin n)) (src : MarkedRing r v rows Z W) (ne : rows ≠ [])
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (red : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+2 ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  cases rows with
  | nil => contradiction
  | cons row rows =>
    have size := ring_packing_size src all
    by_cases single : rows=[]
    · subst rows
      exact read_base_ring v row Z W src (by simpa [chainColorWord,Nat.add_assoc] using size) ht order
    have red' : (chainColorWord ChainLink.red rows).length+2 ≤ t := by
      change (row.root :: (row.red++chainColorWord ChainLink.red rows)).length+2 ≤ t at red
      simp at red; omega
    have blue' : (chainColorWord ChainLink.blue rows).length+2 ≤ m := by
      change (row.root :: (row.blue++chainColorWord ChainLink.blue rows)).length+2 ≤ m at blue
      simp at blue; omega
    obtain ⟨X,Y,c⟩|⟨A,B,next⟩ := split_marked_ring v row rows Z W src (by omega) single
    · have total := chain_packing_size c all
      obtain done|⟨A,B,next,_⟩ := close_fitting_chain v rows X Y c single (by simpa [lengths] using total) red' blue' ht order
      · exact done
      · exact finish_marked_ring v rows A B next single all room ht order red' blue'
    · exact finish_marked_ring v rows A B next single all room ht order red' blue'
termination_by rows.length

theorem finish_fitting_chain {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (src : ChainPacking r v rows X Y 0) (ne : rows ≠ [])
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (red : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+2 ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  obtain done|⟨A,B,ring,_⟩ := close_fitting_chain v rows X Y src ne
    (by simpa [lengths] using chain_packing_size src all) red blue ht order
  · exact done
  · exact finish_marked_ring v rows A B ring ne all room ht order red blue

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def LastChainCompletion {n : ℕ} (r : Multiset ℕ) (t m : ℕ) : Prop :=
  ∀ v X Y (S : KCycle n), ChainPacking r v [] X Y {S} → Realizes n (t ::ₘ m ::ₘ r)

theorem lengths_sum_lower {n : ℕ} (C : Family (Fin n)) : 3*C.card ≤ (lengths C).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [lengths]
  | cons A C ih =>
    have lo : 3 ≤ A.length := A.isCycle.three_le_length
    change 3*(A ::ₘ C).card ≤ ((A ::ₘ C).map SimpleGraph.Cycle.length).sum
    rw [card_cons,map_cons,sum_cons]; change 3*C.card ≤ (C.map SimpleGraph.Cycle.length).sum at ih; omega

private theorem choose_end_cut (t m R B x y s k a : ℕ) (lo : 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ s ∧ 3*k ≤ a)
    (total : x+y+R+B+(s+a)=t+m) (red : R+(k+1)+2 ≤ t) (blue : B+(k+1)+2 ≤ m) :
    ∃ i j, 0 < i ∧ 0 < j ∧ x=i+j ∧ (i+R)+k+2 ≤ t ∧ (j+B)+k+2 ≤ m := by
  let i := max 1 (x-(m-B-k-2))
  exact ⟨i,x-i,by dsimp [i]; omega⟩

theorem finish_detached_chain {n t m : ℕ} {r : Multiset ℕ}
    (last : LastChainCompletion (n := n) r t m) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (v : Fin n) (rows : List (ChainLink (Fin n))) (X Y : List (Fin n)) (C : Family (Fin n))
    (src : ChainPacking r v rows X Y C) (active : rows≠[] ∨ C≠0)
    (red : (chainColorWord ChainLink.red rows).length+C.card+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+C.card+2 ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  classical
  by_cases empty : C=0
  · subst C
    exact finish_fitting_chain v rows X Y src (active.resolve_right (by simp)) all room ht order
      (by simpa using red) (by simpa using blue)
  obtain ⟨S,hs⟩ := exists_mem_of_ne_zero empty
  let P := C.erase S
  have head : S ::ₘ P=C := cons_erase hs
  have input : ChainPacking r v rows X Y (S ::ₘ P) := head ▸ src
  by_cases done : rows=[] ∧ P=0
  · obtain ⟨e,hp⟩ := done
    subst rows; rw [hp] at input; exact last v X Y S (by simpa using input)
  have total := chain_packing_size input all
  have px : 2 ≤ X.length := by obtain ⟨_,_,h,_⟩ := src; exact h
  have py : 2 ≤ Y.length := by obtain ⟨_,_,_,h,_⟩ := src; exact h
  have ls : 3 ≤ S.length := S.isCycle.three_le_length
  have card : C.card=P.card+1 := by rw [←head,card_cons]
  have sum : (lengths (S ::ₘ P)).sum=S.length+(lengths P).sum := by simp [lengths]
  rw [sum] at total
  obtain ⟨i,j,hi,hj,ij,fr,fb⟩ := choose_end_cut t m _ _ _ _ _ _ _
    ⟨by omega,by omega,ls,lengths_sum_lower P⟩ total (by omega) (by omega)
  obtain ⟨W,_,h⟩|⟨row,W,li,lj,_,h⟩ := absorb_with_lengths input i j hi hj ij
  · exact finish_detached_chain last all room ht order v rows W Y P h (by tauto) (by omega) (by omega)
  · have rr : (chainColorWord ChainLink.red (row::rows)).length =
        i+(chainColorWord ChainLink.red rows).length := by
      change (row.root :: (row.red++chainColorWord ChainLink.red rows)).length = _; simp; omega
    have bb : (chainColorWord ChainLink.blue (row::rows)).length =
        j+(chainColorWord ChainLink.blue rows).length := by
      change (row.root :: (row.blue++chainColorWord ChainLink.blue rows)).length = _; simp; omega
    exact finish_detached_chain last all room ht order v (row::rows) W Y P h (.inl (by simp)) (by rw [rr]; exact fr) (by rw [bb]; exact fb)
termination_by C.card
decreasing_by all_goals change P.card < C.card; omega

theorem one_junction_of_last
    (last : ∀ {n t m : ℕ} (r : Multiset ℕ), (allEdges (Fin n)).card - n / 2 =r.sum+t+m →
      t+m ≤ n+1 → 6 ≤ t → t ≤ m → LastChainCompletion (n := n) r t m) :
    OneJunctionCompletion := by
  intro n m t Q D z pack size ht order room disc cover du other _
  obtain ⟨X,Y,C,h,nonempty,budget,_⟩ := read_disconnected_chain Q D z pack disc du other cover
  have all := (off_card pack).symm
  simp only [card_add,packed_cycle_count,size] at all
  have exactSize : (allEdges (Fin n)).card - n / 2 =(lengths Q).sum+t+m := by omega
  exact finish_detached_chain (last (lengths Q) exactSize (by omega) ht order) exactSize (by omega) ht order
    z [] X Y C h (.inr nonempty) (by simpa [chainColorWord] using budget) (by simpa [chainColorWord] using (le_trans budget order))

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

def fourStubs {V} (a b c d p q r s : V) : Multiset (Sym2 V) := {s(a,p)}+{s(b,q)}+{s(c,r)}+{s(d,s)}

theorem four_stub_transfer {V} [DecidableEq V] [Fintype V] (P : Family V) (u v p q r s : V)
    (K : Multiset (Sym2 V)) (du : (leaveEnds K).count u=0) (dv : (leaveEnds K).count v=2)
    (away : v≠u ∧ v≠p ∧ v≠q ∧ v≠r ∧ v≠s)
    (pack : covered P+(fourStubs u u u u p q r s+K) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      let ok := fun a b c d => covered Q+(fourStubs a b c d p q r s+K) ∈ offMatch V
      ok v v u u ∨ ok u u v v ∨ ok v u v u ∨ ok v u u v ∨ ok u v v u ∨ ok u v u v := by
  classical
  let E := fourStubs u u u u p q r s+K
  have add (w : V) (A B : Multiset (Sym2 V)) :
      (leaveEnds (A+B)).count w=(leaveEnds A).count w+(leaveEnds B).count w := by simp only [leaveEnds,add_bind,count_add]
  have one (x a b : V) : (leaveEnds ({s(a,b)} : Multiset (Sym2 V))).count x =
      (if x=a then 1 else 0)+(if x=b then 1 else 0) := by
    simpa [route] using count_route a b x []
  obtain ⟨Q,R,w,z,wz,_,_,eq,len,done,_⟩ := transfer_incident_pair P E pack u v (by
    simp only [E,fourStubs,add,one,away.1,away.2.1,away.2.2.1,away.2.2.2.1,away.2.2.2.2,if_false,if_true,dv,du]; omega)
  have options {i : V} (h : s(u,i) ∈ E) : i=p ∨ i=q ∨ i=r ∨ i=s := by
    rcases mem_add.mp h with h|h
    · simp [fourStubs] at h; grind
    · have mem : u ∈ leaveEnds K := mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
      exact False.elim ((count_pos.mpr mem).ne' du)
  have wopt := options (eq ▸ mem_cons_self ..)
  have zopt := options (eq ▸ mem_cons_of_mem (mem_cons_self ..))
  have finish (a b c d : V) (rest : Multiset (Sym2 V))
      (old : E={s(u,w)}+{s(u,z)}+rest) (new : fourStubs a b c d p q r s+K={s(v,w)}+{s(v,z)}+rest) :
      covered Q+(fourStubs a b c d p q r s+K) ∈ offMatch V := by
    have er : R=rest := by
      apply add_left_cancel (a := ({s(u,w)}+{s(u,z)} : Multiset (Sym2 V)))
      rw [←old,eq,←singleton_add,←singleton_add]; ac_rfl
    rw [new,←er]; simpa only [←singleton_add,add_assoc] using done
  refine ⟨Q,len,?_⟩
  dsimp only
  rcases wopt with hw|hw|hw|hw <;> rcases zopt with hz|hz|hz|hz <;> subst w <;> subst z
  all_goals first
    | contradiction
    | (left; apply finish _ _ _ _ ({s(u,r)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; left; apply finish _ _ _ _ ({s(u,p)}+{s(u,q)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; left; apply finish _ _ _ _ ({s(u,q)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; left; apply finish _ _ _ _ ({s(u,q)}+{s(u,r)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; right; left; apply finish _ _ _ _ ({s(u,p)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; right; right; apply finish _ _ _ _ ({s(u,p)}+{s(u,r)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem tips {V} (X : List V) (h : 2 ≤ X.length) : ∃ a I b, X=a::(I++[b]) := by
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show X≠[] by rintro rfl; simp at h)
  obtain ⟨b,J,hJ⟩ := List.exists_cons_of_ne_nil (show K.reverse≠[] by simp; rintro rfl; simp at h)
  exact ⟨a,J.reverse,b,by simpa using congrArg (fun L => a::L.reverse) hJ⟩

private theorem loop_edges {V} (u a b : V) (I : List V) :
    route u (a::(I++[b])) u = {s(u,a)}+{s(u,b)}+route a I b := by
  rw [route,route_split a b u I [],route,←singleton_add,Sym2.eq_swap (a := b) (b := u)]; ac_rfl

private theorem detached_polygon {n} (u : Fin n) (Y : List (Fin n)) (nd : (u::Y).Nodup)
    (lo : 2 ≤ Y.length) : ∃ B : KCycle n, (B.edges : Multiset _) = route u Y u ∧
      spareVertices ({B} : Family (Fin n))={u}+(Y : Multiset (Fin n)) := by
  obtain ⟨B,_,edges⟩ := realize_polygon u Y nd lo
  refine ⟨B,edges,Multiset.ext.mpr (fun x => ?_)⟩
  have count := spare_degrees ({B} : Family (Fin n)) x
  have only : covered ({B} : Family (Fin n))=route u Y u := by simpa [covered] using edges
  rw [only,count_route] at count
  rw [count_add]; by_cases h : x=u <;> simp [h] at count ⊢ <;> omega

theorem repair_last_even {n} {r : Multiset ℕ} (u : Fin n) (X Y : List (Fin n)) (S : KCycle n)
    (src : ChainPacking r u [] X Y {S}) (even : S.length%2=0) :
    (∃ (v : Fin n) (A Z : List (Fin n)), ChainPacking r v [] A Z 0 ∧ (Z.length+1)%2=0) ∨
    (∃ (v : Fin n) (A Z : List (Fin n)) (B : KCycle n), ChainPacking r v [] A Z {B} ∧ (Z.length+1)%2=0) := by
  classical
  obtain ⟨P,len,xlo,ylo,nd,full⟩ := src
  obtain ⟨a,I,b,rfl⟩ := tips X xlo
  obtain ⟨c,J,d,rfl⟩ := tips Y ylo
  obtain ⟨v,e,L,f,sv,se,sl⟩ := spare_word S 0
  let X := a::(I++[b])
  let Y := c::(J++[d])
  let Z := e::(L++[f])
  have sv' : spareVertices ({S} : Family (Fin n))={v}+(Z : Multiset (Fin n)) := by
    simpa [Z,spareVertices] using sv
  let U : Multiset (Fin n) := {u}+X+Y+({v}+(Z : Multiset (Fin n)))
  have unique : U.Nodup := by simpa only [chainVertices,add_zero,sv',U,X,Y] using nd
  have z2 : 2 ≤ Z.length := by simp [Z]
  have zev : (Z.length+1)%2=0 := by simp [Z] at sl ⊢; omega
  have names : (u::v::a::b::c::d::(I++J++Z)).Nodup := by
    change (((u::v::a::b::c::d::(I++J++Z)):List (Fin n)):Multiset (Fin n)).Nodup
    convert unique using 1
    simp only [U,X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at names
  let K := route a I b+route c J d+route v Z v
  have counts (w : Fin n) (wa : w≠a) (wb : w≠b) (wc : w≠c) (wd : w≠d)
      (wI : w∉I) (wJ : w∉J) (wZ : w∉Z) :
      (leaveEnds K).count w = if w=v then 2 else 0 := by
    have add (A B : Multiset (Sym2 (Fin n))) : (leaveEnds (A+B)).count w=(leaveEnds A).count w+(leaveEnds B).count w := by
      simp only [leaveEnds,add_bind,count_add]
    simp [K,add,count_route,wa,wb,wc,wd,wI,wJ,wZ]; split_ifs <;> omega
  have only : covered ({S} : Family (Fin n))=route v Z v := by simpa [covered,Z] using se
  obtain ⟨Q,lQ,res⟩ := four_stub_transfer P u v a b c d K
    (by rw [counts u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg (by tauto)])
    (by rw [counts v (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl])
    (by grind) (by convert full using 1; simp only [chainStart,chainLinks,add_zero,only,loop_edges,K,fourStubs]; ac_rfl)
  have makeSpare (A B : List (Fin n)) (a2 : 2 ≤ A.length) (b2 : 2 ≤ B.length)
      (verts : (A : Multiset (Fin n))+B=(X : Multiset (Fin n))+Y)
      (repack : covered Q+(route v A v+route u B u+route v Z v) ∈ offMatch (Fin n)) :
      ∃ (v : Fin n) (A Z : List (Fin n)) (B : KCycle n), ChainPacking r v [] A Z {B} ∧ (Z.length+1)%2=0 := by
    have eq : {v}+(A : Multiset (Fin n))+Z+({u}+(B : Multiset (Fin n)))=U := by
      calc _ = {u}+((A : Multiset (Fin n))+B)+({v}+(Z : Multiset (Fin n))) := by ac_rfl
           _ = U := by rw [verts]; unfold U; ac_rfl
    have sub : {u}+(B : Multiset (Fin n)) ≤ U := eq ▸ Multiset.le_add_left _ _
    have nb : (u::B).Nodup := by
      change ((u :: B : List (Fin n)) : Multiset (Fin n)).Nodup
      rw [←Multiset.cons_coe,←singleton_add]; exact Multiset.nodup_of_le sub unique
    obtain ⟨T,et,vt⟩ := detached_polygon u B nb b2
    refine ⟨v,A,Z,T,⟨Q,lQ.trans len,a2,z2,by simpa only [chainVertices,add_zero,vt,eq] using unique,?_⟩,zev⟩
    convert repack using 1; simp only [chainStart,chainLinks,add_zero,covered,singleton_bind,et]; ac_rfl
  have joined (p q h k : Fin n) (A B : List (Fin n))
      (verts : (p::(A++[q]) : List (Fin n))+(h::(B++[k]) : Multiset (Fin n))=(X : Multiset (Fin n))+Y)
      (paths : route p A q+route h B k=route a I b+route c J d)
      (repack : covered Q+(fourStubs v u u v p q h k+K) ∈ offMatch (Fin n)) :
      ∃ (v : Fin n) (A Z : List (Fin n)), ChainPacking r v [] A Z 0 ∧ (Z.length+1)%2=0 := by
    let W := p :: (A++q::u::h::(B++[k]))
    have word : (W : Multiset (Fin n)) = {u}+((X : Multiset (Fin n))+Y) := by
      rw [←verts]; simp only [W,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    refine ⟨v,W,Z,⟨Q,lQ.trans len,by simp [W]; omega,z2,?_,?_⟩,zev⟩
    · simp only [chainVertices,add_zero,spareVertices,zero_bind,word]
      convert unique using 1; unfold U; ac_rfl
    · convert repack using 1; simp only [chainStart,chainLinks,covered,zero_bind,add_zero]
      unfold W; rw [route,route_split p q v A (u::h::(B++[k])),route,route,route,route_split h k v B [],route]
      unfold K fourStubs; rw [←paths]
      rw [show route v Z v = {s(v,e)}+route e (L++[f]) v by rw [show Z=e::(L++[f]) from rfl,route,singleton_add]]
      simp only [←singleton_add]; rw [Sym2.eq_swap (a := q) (b := u),Sym2.eq_swap (a := k) (b := v)]; ac_rfl
  rcases res with h|h|h|h|h|h
  · apply Or.inr; apply makeSpare X Y xlo ylo rfl
    convert h using 1; simp only [X,Y,loop_edges,fourStubs,K]; ac_rfl
  · apply Or.inr; apply makeSpare Y X ylo xlo (add_comm ..)
    convert h using 1; simp only [X,Y,loop_edges,fourStubs,K]; ac_rfl
  · left; apply joined a b d c I J.reverse _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse]
  · exact Or.inl (joined a b c d I J rfl rfl h)
  · left; apply joined b a d c I.reverse J.reverse _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse,route_reverse]
  · left; apply joined b a c d I.reverse J _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem finish_flower_chain {n m t : ℕ} {r : Multiset ℕ} (u : Fin n) (X Y : List (Fin n))
    (src : ChainPacking r u [] X Y 0) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (ht : 6 ≤ t) (order : t ≤ m) (safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have sizes : (X.length+1)+(Y.length+1)=t+m := by
    simpa only [chainColorWord,List.flatMap_nil,List.length_nil,add_zero,lengths,map_zero,sum_zero] using chain_packing_size src all
  obtain ⟨P,len,lx,ly,nd,full⟩ := src
  have petal : TwoPetals (n := n) r (X.length+1) (Y.length+1) := by
    refine ⟨P,u,X,Y,len,?_,rfl,rfl,?_⟩
    · change (((u::(X++Y)):List (Fin n)):Multiset (Fin n)).Nodup
      simpa only [chainVertices,spareVertices,zero_bind,add_zero,←Multiset.cons_coe,←Multiset.coe_add,
        ←singleton_add,add_assoc] using nd
    · simpa only [chainStart,chainLinks,covered,zero_bind,add_zero] using full
  have swapped : TwoPetals (n := n) r (Y.length+1) (X.length+1) := by
    obtain ⟨Q,v,A,B,l,good,a,b,e⟩ := petal
    exact ⟨Q,v,B,A,l,(List.perm_append_comm.cons v).nodup_iff.mp good,b,a,by rw [add_comm (route v B v)]; exact e⟩
  have read {p q : ℕ} (W : TwoPetals (n := n) r p q) (lo : 3 ≤ p) (sum : p+q=t+m)
      (bound : p ≤ m) (par : m%2=1 ∨ t%2=1 ∨ p%2=0) : Realizes n (t ::ₘ m ::ₘ r) := by
    have src' : TwoPetals (n := n) r p (m+t-p) := by rwa [show m+t-p=q by omega]
    have win := prescribed_flower r ht order lo bound par src'
    simpa only [cons_swap m t] using win
  by_cases p : X.length ≤ Y.length
  · exact read petal (by omega) sizes (by omega) (by omega)
  · exact read swapped (by omega) (by omega) (by omega) (by omega)

private theorem finish_last_safe {n t m : ℕ} {r : Multiset ℕ} (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m) (u : Fin n) (X Y : List (Fin n)) (S : KCycle n)
    (src : ChainPacking r u [] X Y {S}) (safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have total : X.length+1+(Y.length+1)+S.length=t+m := by simpa [chainColorWord,lengths] using chain_packing_size src all
  have bounds : 2 ≤ X.length ∧ 2 ≤ Y.length := by
    obtain ⟨_,_,xlo,ylo,_,_⟩ := src
    exact ⟨xlo,ylo⟩
  have sl : 3 ≤ S.length := S.isCycle.three_le_length
  let i := max 1 (X.length+1-(m-2))
  let j := X.length+1-i
  have lim : 0 < i ∧ 0 < j ∧ X.length+1=i+j ∧ i+2 ≤ t ∧ j+2 ≤ m := by dsimp [i,j]; omega
  have source : ChainPacking r u [] X Y (S ::ₘ 0) := by simpa using src
  rcases absorb_with_lengths source i j lim.1 lim.2.1 lim.2.2.1 with ⟨W,_,h⟩|⟨row,W,li,lj,_,h⟩
  · exact finish_flower_chain u W Y h all ht order safe
  · apply finish_fitting_chain u [row] W Y h (by simp) all room ht order
    · simp [chainColorWord] at *; omega
    · simp [chainColorWord] at *; omega

theorem last_chain_complete {n t m : ℕ} (r : Multiset ℕ) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m) : LastChainCompletion (n := n) r t m := by
  intro u X Y S src
  by_cases safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0
  · exact finish_last_safe all room ht order u X Y S src safe
  by_cases other : (X.length+1)%2=0
  · have swap : ChainPacking r u [] Y X {S} := by
      obtain ⟨P,len,xl,yl,nd,pack⟩ := src
      refine ⟨P,len,yl,xl,?_,?_⟩
      · convert nd using 1; ac_rfl
      · convert pack using 1; simp only [chainStart]; ac_rfl
    exact finish_last_safe all room ht order u Y X S swap (.inr (.inr other))
  have total : X.length+1+(Y.length+1)+S.length=t+m := by simpa [chainColorWord,lengths] using chain_packing_size src all
  rcases repair_last_even u X Y S src (by omega) with ⟨v,A,Z,h,e⟩|⟨v,A,Z,B,h,e⟩
  · exact finish_flower_chain v A Z h all ht order (.inr (.inr e))
  · exact finish_last_safe all room ht order v A Z B h (.inr (.inr e))

theorem join_cycles : EvenJoinProof.AlspachTransfer.JoinStatement :=
  join_of_one_junction (one_junction_of_last last_chain_complete)

end EvenJoinProof.AlspachSwitch

theorem even_join_cycles : EvenJoinProof.EvenJoinCycles := by
  intro n he hn r a b ha hab hb room src
  exact EvenJoinProof.AlspachSwitch.evenRealizes_iff.mpr
    (EvenJoinProof.AlspachSwitch.join_cycles n he hn r a b ha hab hb room
      (EvenJoinProof.AlspachSwitch.evenRealizes_iff.mp src))

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1.H3 := even_join_cycles
