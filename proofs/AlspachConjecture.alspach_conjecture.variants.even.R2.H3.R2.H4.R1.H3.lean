import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic

/-! Ancestor lists with at most one Hamilton cycle. -/

/- BHPSwitch_PolygonSwitch -/
section
namespace OMA.AlspachSwitch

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

end OMA.AlspachSwitch
end

/- BHPSwitch_PinList -/
section
namespace OMA.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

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

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchEndpoints -/
section
namespace OMA.AlspachSwitch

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

theorem endpoint_pairing (bound : ∀ v, G.degree v ≤ 2) :
    ∃ partner : {v // G.degree v = 1} → {v // G.degree v = 1},
      Function.Involutive partner ∧ ∀ x, partner x ≠ x ∧
        ∃ p : G.Walk x.val (partner x).val, p.IsPath := by
  classical
  let mate (x : {v // G.degree v = 1}) := (unique_other_end G bound x.val x.property).exists.choose
  have spec (x : {v // G.degree v = 1}) :
      mate x ≠ x.val ∧ G.Reachable x.val (mate x) ∧ G.degree (mate x) = 1 :=
    (unique_other_end G bound x.val x.property).exists.choose_spec
  let partner (x : {v // G.degree v = 1}) : {v // G.degree v = 1} := ⟨mate x, (spec x).2.2⟩
  refine ⟨partner, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact (unique_other_end G bound (partner x).val (partner x).property).unique
      (spec (partner x)) ⟨(spec x).1.symm, (spec x).2.1.symm, x.property⟩
  · intro x
    exact ⟨fun e => (spec x).1 (congrArg Subtype.val e), (spec x).2.1.exists_isPath⟩

theorem toggle_component [DecidableEq V] (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃ y : V, y ≠ x ∧ ∃ selected : Finset V, ∀ v,
      Odd ((G.neighborFinset v).filter (· ∈ selected)).card ↔ v = x ∨ v = y := by
  classical
  obtain ⟨y, ⟨hy, hxy, hy1⟩, unique⟩ := unique_other_end G bound x hx
  let selected := Finset.univ.filter (G.Reachable x)
  refine ⟨y, hy, selected, ?_⟩
  intro v
  by_cases hr : G.Reachable x v
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = G.neighborFinset v := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans ((G.mem_neighborFinset v w).mp hw).reachable⟩
    rw [hf, G.card_neighborFinset_eq_degree]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hv : v = x
      · exact Or.inl hv
      · have := bound v
        exact Or.inr (unique v ⟨hv, hr, by omega⟩)
    · rintro (rfl | rfl) <;> simp [*]
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw hw'
      have hreach := (Finset.mem_filter.mp hw').2
      exact hr (hreach.trans ((G.mem_neighborFinset v w).mp hw).symm.reachable)
    have hvx : v ≠ x := by rintro rfl; exact hr Reachable.rfl
    have hvy : v ≠ y := by rintro rfl; exact hr hxy
    simp [hf, hvx, hvy]

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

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

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f ∧
          P.Rel (fun C D => D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered], .zero⟩⟩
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
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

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

theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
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

theorem packing_switch_tracked [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) ∧
        ∃ S : Set V, P.Rel (fun C D => D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨z,hz,hi,Q,nd,lQ,eQ,_⟩ := packing_switch_tracked hne P pack w hw
  exact ⟨z,hz,hi,Q,nd,lQ,eQ⟩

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
    obtain ⟨P',lP,eP,_⟩ := hp S _ (edgeSwap_rule ..) c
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

end OMA.AlspachSwitch
end

/- BHPSwitch_LeaveSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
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

theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨z, hz, h1, P', _, hl, hp⟩ := packing_switch hne P pack w ((diff w).mp hw)
  exact ⟨z, hz, (diff z).mpr h1, P', hl, by rw [hp, ← Multiset.map_add, full, full_swap]⟩

theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨w,hw,z,hz,ne,hi,Q,lQ,hQ⟩ := packing_switch_avoiding hne P pack O F cut sep
    (fun x hx => (diff x).mp (odd x hx))
  exact ⟨w,hw,z,hz,ne,(diff z).mpr hi,Q,lQ,by rw [hQ,← Multiset.map_add,full,full_swap]⟩

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def CycleAgreesOn {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private theorem vertex_preserved {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e := by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

theorem switched_cycle_agrees {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleAgreesOn {t | Outside u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(vertex_preserved hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(vertex_preserved hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (edgeSwap_rule u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (edgeSwap_involutive u v S).injective (eq.trans fix.symm) ▸ he'

def CycleTrace {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  CycleAgreesOn {t | Outside u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

theorem switched_cycle_trace {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleTrace u v C D := by
  classical
  refine ⟨switched_cycle_agrees S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

theorem packing_switch_equivalent {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧ ∃ Q : Family V,
      (covered Q).Nodup ∧ covered Q = (covered P).map (edgeSwap u v {w,z}) ∧
      P.Rel (CycleTrace u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := packing_switch_tracked hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => switched_cycle_trace S _ _ step.1 step.2)

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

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
      P.Rel (CycleTrace u v) Q ∧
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
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => switched_cycle_trace S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

/- MixedLeaveSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

theorem matchingOrEmpty_map {M : Multiset (Sym2 V)} (h : MatchingOrEmpty M) (g : V ≃ V) :
    MatchingOrEmpty (M.map (Sym2.map g)) := by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp

theorem switch_mixed_leave [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : (covered P + M) + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have nd : (covered P + M).Nodup :=
    nodup_of_le (show covered P + M ≤ allEdges V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  have chooseSwitch : ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := packing_switch_equivalent hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (CycleTrace u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,full_swap]⟩

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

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

end OMA.AlspachSwitch
end

/- BHPSwitch_EmbeddedSwitch -/
section
namespace OMA.AlspachSwitch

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
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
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

end OMA.AlspachSwitch
end

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ (P' : Family W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (CycleTrace (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (covered P' + N) + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := switch_mixed_leave (fun e => hne (f.injective e)) P M _ hm full (f w)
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
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end BHP
end

/- TriangleDetach -/
section
namespace BHP.TriangleDetach

open Multiset SimpleGraph OMA.AlspachSwitch

def joinCore (p q : Fin 6) := route p [2,3] p + route 5 [q] 4

theorem join_or_relocate {V : Type*} [Fintype V] [DecidableEq V] (f : Fin 6 ↪ V) (q : Fin 6) (hq : q=0 ∨ q=1)
    (T : List V) (nd : T.Nodup) (fresh : ∀ i, f i ∉ T) (P : Family V)
    (M F : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (noF : ∀ t, incidence (f 0) (f 1) t F = 0) (fixF : ∀ S, F.map (edgeSwap (f 0) (f 1) S) = F)
    (full : (covered P + M) + ((joinCore 0 q).map (Sym2.map f) + (route (f 4) T (f 5) + F)) = allEdges V) :
    ∃ N, (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f 0) (f 1)))) ∧
    ((∃ C : Family V, (covered C + N) + F = allEdges V ∧
      C.map SimpleGraph.Cycle.length = (T.length+6) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family V, P.Rel (CycleTrace (f 0) (f 1)) Q ∧ Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (covered Q + N) + ((joinCore 1 q).map (Sym2.map f) + (route (f 4) T (f 5) + F)) = allEdges V)) := by
  have outside (i : Fin 6) (h₀ : i ≠ 0) (h₁ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₀ (f.injective e),fun e => h₁ (f.injective e)⟩
  obtain ⟨clear,fixed⟩ := route_avoids_poles T (outside 4 (by decide) (by decide))
    (outside 5 (by decide) (by decide)) (fun t ht => ⟨fun e => fresh 0 (e ▸ ht),fun e => fresh 1 (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,N,hN,rel,lQ,hQ⟩ := embedded_mixed_switch f 0 1 2 (by decide) (joinCore 0 q)
    (by rcases hq with rfl|rfl <;> decide) _ (by intro t; rw [incidence_add,clear,noF,zero_add])
    (by intro S; rw [Multiset.map_add,fixed,fixF]) P M matchOK full
  refine ⟨N,hN,?_⟩
  by_cases same : z=3
  · right
    have e : (joinCore 0 q).map (pairSwitch 0 1 2 z) = joinCore 1 q := by
      subst z; rcases hq with rfl|rfl <;> decide
    exact ⟨Q,rel,lQ,e ▸ hQ⟩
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
      convert hQ using 1
      ac_rfl
    · simp [hC,lQ,hs]; omega

end BHP.TriangleDetach
end

/- MoveTriangle -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem move_triangle {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (C : SimpleGraph.Cycle (completeGraph V)) (u v a b y : V) (nd : [u,v,a,b].Nodup)
    (hit : y ∈ C.walk.support) (pole : (y = u ∧ v ∉ C.walk.support) ∨ (y = v ∧ u ∉ C.walk.support))
    (ac : a ∉ C.walk.support) (bc : b ∉ C.walk.support) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (route u [a,b] u + C.edges) = allEdges V) :
    ∃ N, (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      ((∃ Q : Family V, covered Q + N = allEdges V ∧
        Q.map SimpleGraph.Cycle.length = (C.length+3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
       ∃ Q : Family V, P.Rel (CycleTrace u v) Q ∧ Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        (covered Q + N) + (route v [a,b] v + C.edges) = allEdges V) := by
  obtain ⟨L,nC,sz,lC,eC,mem⟩ := read_polygon C y hit
  obtain ⟨p,S,rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by rintro rfl; simp at sz)
  obtain ⟨q,T,eq⟩ := List.exists_cons_of_ne_nil (show S.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have es : S = T.reverse ++ [q] := by simpa using congrArg List.reverse eq
  subst S
  let R := T.reverse
  have edge : (C.edges : Multiset (Sym2 V)) = route q [y] p + route p R q := by
    rw [eC]
    change route y (p :: (R ++ [q])) y = _
    simp only [route,route_split p q y R [],← singleton_add]
    ac_rfl
  have ready : [u,v,a,b,p,q].Nodup ∧ ∀ x ∈ [u,v,a,b,p,q], x ∉ R := by
    have aa := mt (mem a).mp ac
    have bb := mt (mem b).mp bc
    rcases pole with ⟨rfl,no⟩|⟨rfl,no⟩
    all_goals
      have off := mt (mem _).mp no
      clear * - nd nC aa bb off
      simp [List.nodup_cons,List.nodup_append,R] at *
      grind
  have nr : R.Nodup := by simp [R,List.nodup_cons,List.nodup_append] at nC ⊢; tauto
  let f : Fin 6 ↪ V := ⟨[u,v,a,b,p,q].get,ready.1.injective_get⟩
  obtain ⟨j,jok,jy⟩ : ∃ j : Fin 6, (j = 0 ∨ j = 1) ∧ f j = y := by
    rcases pole with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨0,.inl rfl,rfl⟩
    · exact ⟨1,.inr rfl,rfl⟩
  have mapCore (i : Fin 6) : (TriangleDetach.joinCore i j).map (Sym2.map f) =
      route (f i) [a,b] (f i) + route q [y] p := by
    rw [TriangleDetach.joinCore,Multiset.map_add,map_route,map_route]
    change _ + route q [f j] p = _
    rw [jy]
    rfl
  obtain ⟨N,hN,out⟩ := TriangleDetach.join_or_relocate f j jok R nr
    (fun i => ready.2 _ (List.get_mem [u,v,a,b,p,q] i)) P M 0 hm (by simp [incidence]) (by simp) (by
      rw [add_zero,mapCore]
      rw [edge,← add_assoc (route u [a,b] u)] at full
      exact full)
  refine ⟨N,hN,?_⟩
  rcases out with ⟨Q,eQ,lQ⟩|⟨Q,rel,lQ,eQ⟩
  · left
    refine ⟨Q,by simpa using eQ,?_⟩
    have len : R.length+6 = C.length+3 := by simp [R] at lC ⊢; omega
    simpa [len] using lQ
  · right
    refine ⟨Q,rel,lQ,?_⟩
    rw [mapCore,add_zero] at eQ
    rw [edge,← add_assoc (route v [a,b] v)]
    exact eQ

end BHP
end

/- TriangleOutside -/
section
namespace BHP.TriangleOutside
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def internal (U : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => a ∈ U ∧ b ∈ U,fun _ _ => propext and_comm⟩

instance (U : Finset V) (e : Sym2 V) : Decidable (internal U e) :=
  Sym2.rec (fun a b => inferInstanceAs (Decidable (a ∈ U ∧ b ∈ U))) (by intros; apply Subsingleton.elim) e

def edgeCount (U : Finset V) (E : Multiset (Sym2 V)) := (E.filter (internal U)).card

private theorem path_bound (U : Finset V) (b : V) (hb : b ∉ U) (xs : List V) (a : V) :
    edgeCount U (route a xs b) +
      (if a ∉ U ∧ ∃ x ∈ xs, x ∈ U then 1 else 0) ≤ (xs.filter (· ∈ U)).length := by
  classical
  have edge (p q : V) : internal U s(p,q) ↔ p ∈ U ∧ q ∈ U := Iff.rfl
  induction xs generalizing a with
  | nil => simp [edgeCount,route,edge,hb]
  | cons x xs ih =>
    have next := ih x
    by_cases ha : a ∈ U <;> by_cases hx : x ∈ U <;>
      by_cases tail : ∃ t ∈ xs, t ∈ U <;>
      simp [edgeCount,route,edge,ha,hx,tail] at next ⊢ <;> omega

theorem cycle_internal_lt (U : Finset V) (C : SimpleGraph.Cycle (completeGraph V))
    {a b : V} (ha : a ∉ U) (ca : a ∈ C.walk.support) (hb : b ∈ U) (cb : b ∈ C.walk.support) :
    edgeCount U C.edges < U.card := by
  classical
  obtain ⟨xs,nd,_,_,he,hm⟩ := read_polygon C a ca
  have bx : b ∈ xs := (List.mem_cons.mp ((hm b).mpr cb)).resolve_left (fun eq => ha (eq ▸ hb))
  have cnt := path_bound U a ha xs a
  rw [if_pos ⟨ha,b,bx,hb⟩] at cnt
  have hn := ((List.nodup_cons.mp nd).2.filter (fun x => decide (x ∈ U)))
  have lim : (xs.filter (· ∈ U)).toFinset ⊆ U := by simp [Finset.subset_iff]
  have card := Finset.card_le_card lim
  rw [List.toFinset_card_of_nodup hn] at card
  rw [he]
  omega

end BHP.TriangleOutside
end

/- OutsideCounts -/
section
namespace BHP.TriangleOutside

open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeCount_full (U : Finset V) : edgeCount U (allEdges V) = U.card.choose 2 := by
  classical
  let f : Sym2 U ↪ Sym2 V := ⟨Sym2.map Subtype.val,Sym2.map.injective Subtype.val_injective⟩
  have eq : (completeGraph V).edgeFinset.filter (internal U) =
      (completeGraph U).edgeFinset.map f := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_filter,mem_edgeFinset,mem_edgeSet,Finset.mem_map]
      change (a ≠ b ∧ a ∈ U ∧ b ∈ U) ↔ _
      constructor
      · rintro ⟨ne,ha,hb⟩
        exact ⟨s((⟨a,ha⟩ : U),(⟨b,hb⟩ : U)),fun h => ne (congrArg Subtype.val h),rfl⟩
      · rintro ⟨e,he,ef⟩
        induction e using Sym2.ind with
        | h c d =>
          change c ≠ d at he
          change s(c.val,d.val) = s(a,b) at ef
          have ne := fun eq => he (Subtype.ext eq)
          rcases Sym2.eq_iff.mp ef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨ne,c.property,d.property⟩
          · exact ⟨Ne.symm ne,d.property,c.property⟩
  change ((completeGraph V).edgeFinset.filter (internal U)).card = _
  rw [eq, Finset.card_map]
  simpa using card_edgeFinset_top_eq_card_choose_two (V := U)

omit [Fintype V] in
theorem edgeCount_matching (U : Finset V) {M : Multiset (Sym2 V)}
    (ok : MatchingOrEmpty M) : 2 * edgeCount U M ≤ U.card := by
  classical
  rcases ok with rfl|⟨mate,_,free,edge⟩
  · simp [edgeCount]
  let E := (M.filter (internal U)).toFinset
  have mk (e : E) : ∃ a b : V, e.val = s(a,b) := by
    induction e.val using Sym2.ind with
    | h a b => exact ⟨a,b,rfl⟩
  choose a b pair using mk
  have facts (e : E) : a e ∈ U ∧ b e ∈ U ∧ a e ≠ b e ∧ mate (a e) = b e ∧ mate (b e) = a e := by
    have h := e.property
    change e.val ∈ (M.filter (internal U)).toFinset at h
    rw [pair,mem_toFinset,mem_filter] at h
    change _ ∧ (a e ∈ U ∧ b e ∈ U) at h
    have hc := count_pos.mpr h.1
    have hc' := hc
    rw [edge] at hc
    rw [Sym2.eq_swap,edge] at hc'
    split at hc <;> split at hc' <;> grind
  let pick (p : E × Bool) : U := if p.2 then ⟨a p.1,(facts p.1).1⟩ else ⟨b p.1,(facts p.1).2.1⟩
  have inj : Function.Injective pick := by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have v := congrArg Subtype.val h
    have he := facts e
    have hd := facts d
    have eq : e = d := by
      apply Subtype.ext
      rw [pair,pair]
      cases i <;> cases j <;> simp [pick] at v <;> simp <;> grind
    subst d
    have ne : a e ≠ b e := (facts e).2.2.1
    cases i <;> cases j
    · rfl
    · exact (ne v.symm).elim
    · exact (ne v).elim
    · rfl
  have bound := Fintype.card_le_of_injective pick inj
  have nd : M.Nodup := nodup_iff_count_le_one.mpr (fun e => by
    induction e using Sym2.ind with
    | h a b => rw [edge]; split <;> decide)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at bound
  dsimp only [E] at bound
  rw [Nat.mul_comm,Multiset.toFinset_card_of_nodup (nd.filter _)] at bound
  exact bound

end BHP.TriangleOutside
end

/- AddThreeSelection -/
section
namespace BHP.TriangleOutside

open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem support_size (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length := by
  obtain ⟨L,nd,_,len,_,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  rw [show C.walk.support.toFinset = (C.base :: L).toFinset by ext x; simpa using (mem x).symm,
    List.toFinset_card_of_nodup nd,len,List.length_cons]

omit [Fintype V] in
theorem meets_once (U : Finset V) (A C : SimpleGraph.Cycle (completeGraph V))
    (off : ∀ x ∈ U, x ∉ C.walk.support) (tri : A.length = 3) (hit : 0 < edgeCount U A.edges) :
    ∀ x ∈ A.walk.support, x ∈ C.walk.support →
      ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y := by
  obtain ⟨L,_,_,l,ed,mem⟩ := read_polygon A A.base A.walk.start_mem_support
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp hit
  obtain ⟨he,ein⟩ := mem_filter.mp he
  change e ∈ (A.edges : Multiset (Sym2 V)) at he
  rw [ed] at he
  simp only [route,mem_cons,mem_singleton] at he
  intro x hx cx y hy cy
  have sx := (mem x).mpr hx
  have sy := (mem y).mpr hy
  have ox : x ∉ U := fun h => off _ h cx
  have oy : y ∉ U := fun h => off _ h cy
  rcases he with rfl|rfl|rfl <;> change _ ∈ U ∧ _ ∈ U at ein <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sx sy <;> grind

omit [Fintype V] in
private theorem extract_hit (U : Finset V) (P : Family V) (hit : 0 < edgeCount U (covered P)) :
    ∃ A R, P = A ::ₘ R ∧ 0 < edgeCount U A.edges := by
  induction P using Multiset.induction_on with
  | empty => simp [covered,edgeCount] at hit
  | cons c P ih =>
    by_cases h : 0 < edgeCount U c.edges
    · exact ⟨c,P,rfl,h⟩
    · have positive : 0 < edgeCount U (covered P) := by
        have eq : edgeCount U (covered (c ::ₘ P)) = edgeCount U c.edges + edgeCount U (covered P) := by
          simp [edgeCount,covered]
        omega
      obtain ⟨a,r,rfl,ha⟩ := ih positive
      exact ⟨a,c ::ₘ r,cons_swap ..,ha⟩

theorem internal_budget (P : Family V) (C H : SimpleGraph.Cycle (completeGraph V))
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (C ::ₘ H ::ₘ P) + M = allEdges V) (ham : H.length = Fintype.card V)
    (U : Finset V) (nonempty : U.Nonempty) (off : ∀ x ∈ U, x ∉ C.walk.support) :
    U.card.choose 2 ≤ (U.card - 1) + U.card / 2 + edgeCount U (covered P) := by
  classical
  have allH (x : V) : x ∈ H.walk.support := by
    have eq : H.walk.support.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((support_size H).trans ham)
    exact List.mem_toFinset.mp (eq ▸ Finset.mem_univ x)
  have o : C.base ∉ U := fun h => off _ h C.walk.start_mem_support
  obtain ⟨b,hb⟩ := nonempty
  have countH := cycle_internal_lt U H o (allH _) hb (allH _)
  have countM := edgeCount_matching U matchOK
  have zeroC : edgeCount U C.edges = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    obtain ⟨em,inside⟩ := mem_filter.mp he
    induction e using Sym2.ind with
    | h a b => exact off a inside.1 (C.walk.fst_mem_support_of_mem_edges em)
  have add (E F : Multiset (Sym2 V)) : edgeCount U (E+F) = edgeCount U E + edgeCount U F := by
    simp [edgeCount]
  have count := congrArg (edgeCount U) full
  simp only [covered,cons_bind] at count
  change edgeCount U ((↑C.edges + (↑H.edges + covered P)) + M) = _ at count
  rw [add,add,add,zeroC,edgeCount_full] at count
  omega

theorem select_two_triangles (P : Family V) (C H : SimpleGraph.Cycle (completeGraph V))
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (C ::ₘ H ::ₘ P) + M = allEdges V) (tri : ∀ A ∈ P, A.length = 3)
    (ham : H.length = Fintype.card V) (room : C.length + 5 ≤ Fintype.card V) :
    ∃ A B R, P = A ::ₘ B ::ₘ R ∧
      (∀ x ∈ A.walk.support, x ∈ C.walk.support →
        ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y) ∧
      (∀ x ∈ B.walk.support, x ∈ C.walk.support →
        ∀ y ∈ B.walk.support, y ∈ C.walk.support → x = y) := by
  classical
  obtain ⟨U,sub,sz⟩ := Finset.exists_subset_card_eq
    (s := C.walk.support.toFinsetᶜ) (n := 5) (by rw [Finset.card_compl,support_size]; omega)
  have off (x) (hx : x ∈ U) : x ∉ C.walk.support := by simpa using sub hx
  have lower := internal_budget P C H M matchOK full ham U (Finset.card_pos.mp (by omega)) off
  rw [sz] at lower
  have need : 4 ≤ edgeCount U (covered P) := by change 10 ≤ 4 + 2 + _ at lower; omega
  obtain ⟨A,R,rfl,ha⟩ := extract_hit U P (by omega)
  have ta := tri A (mem_cons_self ..)
  have limit : edgeCount U A.edges ≤ 3 := calc
    _ ≤ (A.edges : Multiset (Sym2 V)).card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = 3 := A.walk.length_edges.trans ta
  rw [show covered (A ::ₘ R) = (A.edges : Multiset _) + covered R from cons_bind ..] at need
  have sumCount (E F : Multiset (Sym2 V)) : edgeCount U (E+F) = edgeCount U E + edgeCount U F := by simp [edgeCount]
  rw [sumCount] at need
  obtain ⟨B,R,rfl,hb'⟩ := extract_hit U R (by omega)
  exact ⟨A,B,R,rfl,meets_once U A C off ta ha,
    meets_once U B C off (tri B (by simp)) hb'⟩

theorem select_boundary_triangle (P : Family V) (C H : SimpleGraph.Cycle (completeGraph V))
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (C ::ₘ H ::ₘ P) + M = allEdges V) (tri : ∀ A ∈ P, A.length = 3)
    (ham : H.length = Fintype.card V) (room : C.length + 4 = Fintype.card V) :
    ∃ A R, P = A ::ₘ R ∧ (∀ x ∈ A.walk.support, x ∈ C.walk.support →
      ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y) := by
  classical
  let U := C.walk.support.toFinsetᶜ
  have sz : U.card = 4 := by rw [Finset.card_compl,support_size]; omega
  have off (x) (hx : x ∈ U) : x ∉ C.walk.support := by simpa [U] using hx
  have lower := internal_budget P C H M matchOK full ham U (Finset.card_pos.mp (by omega)) off
  rw [sz] at lower
  obtain ⟨A,R,rfl,hit⟩ := extract_hit U P (by change 6 ≤ 3 + 2 + _ at lower; omega)
  exact ⟨A,R,rfl,meets_once U A C off (tri A (by simp)) hit⟩

end BHP.TriangleOutside
end

/- CycleNeighbors -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

private theorem on_route {V : Type*} {x z a b : V} {T : List V} (h : s(x,z) ∈ route a T b) :
    x ∈ a :: T ++ [b] := by
  induction T generalizing a with
  | nil =>
    simp only [route,mem_singleton,Sym2.eq_iff] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | cons t T ih =>
    rcases mem_cons.mp h with h|h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem cycle_two_neighbors {V : Type*} [DecidableEq V] (C : SimpleGraph.Cycle (completeGraph V))
    (a : V) : ∃ x y, ∀ z, s(a,z) ∈ C.edges → z = x ∨ z = y := by
  by_cases h : a ∈ C.walk.support
  · obtain ⟨T,nd,sz,_,ed,_⟩ := read_polygon C a h
    obtain ⟨x,S,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl; simp at sz)
    obtain ⟨y,R,eq⟩ := List.exists_cons_of_ne_nil (show S.reverse ≠ [] by simp; rintro rfl; simp at sz)
    have es : S = R.reverse ++ [y] := by simpa using congrArg List.reverse eq
    subst S
    refine ⟨x,y,?_⟩
    intro z hz
    change s(a,z) ∈ (C.edges : Multiset (Sym2 V)) at hz
    rw [ed,route,route_split x y a R.reverse [],route] at hz
    simp only [mem_cons,mem_add,mem_singleton,Sym2.eq_iff] at hz
    have no := (List.nodup_cons.mp nd).1
    rcases hz with h|(h|h)
    · grind
    · exact (no (on_route h)).elim
    · grind
  · exact ⟨a,a,fun z hz => (h (C.walk.fst_mem_support_of_mem_edges hz)).elim⟩

theorem avoid_two_neighbors {V : Type*} [DecidableEq V] (C H : SimpleGraph.Cycle (completeGraph V))
    (big : 5 ≤ C.length) (a b : V) : ∃ z ∈ C.walk.support, s(a,z) ∉ H.edges ∧ s(b,z) ∉ H.edges := by
  obtain ⟨a₁,a₂,ha⟩ := cycle_two_neighbors H a
  obtain ⟨b₁,b₂,hb⟩ := cycle_two_neighbors H b
  let avoid : Finset V := {a₁,a₂,b₁,b₂}
  have size : avoid.card ≤ 4 := by
    apply (Finset.card_insert_le ..).trans
    have h := Finset.card_insert_le a₂ ({b₁,b₂} : Finset V)
    have h' := Finset.card_insert_le b₁ ({b₂} : Finset V)
    simp only [Finset.card_singleton] at h'
    omega
  obtain ⟨z,mem,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show avoid.card < C.walk.support.toFinset.card by rw [TriangleOutside.support_size]; omega)
  simp only [avoid,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  exact ⟨z,List.mem_toFinset.mp mem,fun h => (ha z h).elim out.1 out.2.1,
    fun h => (hb z h).elim out.2.2.1 out.2.2.2⟩

end BHP
end

/- TriangleEdgeFacts -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem make_triangle (u a b : V) (nd : [u,a,b].Nodup) :
    ∃ A : SimpleGraph.Cycle (completeGraph V), A.length = 3 ∧ (A.edges : Multiset (Sym2 V)) = route u [a,b] u ∧
      ∀ t, t ∈ A.walk.support ↔ t = u ∨ t = a ∨ t = b := by
  obtain ⟨A,lA,eA⟩ := realize_polygon u [a,b] nd (by simp)
  refine ⟨A,lA,eA,?_⟩
  intro t
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil A.isCycle.not_nil]
  change (∃ e ∈ (A.edges : Multiset (Sym2 V)), t ∈ e) ↔ _
  rw [eA]
  simp only [route,mem_cons,mem_singleton]
  constructor
  · rintro ⟨e,(rfl|rfl|rfl),he⟩ <;> simp only [Sym2.mem_iff] at he <;> tauto
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,Or.inl rfl,Sym2.mem_mk_left ..⟩
    · exact ⟨_,Or.inl rfl,Sym2.mem_mk_right ..⟩
    · exact ⟨_,Or.inr (Or.inr rfl),Sym2.mem_mk_left ..⟩

theorem triangle_word_at (A : SimpleGraph.Cycle (completeGraph V)) (u : V) (hu : u ∈ A.walk.support)
    (lA : A.length = 3) : ∃ a b, [u,a,b].Nodup ∧ (A.edges : Multiset (Sym2 V)) = route u [a,b] u ∧
      ∀ t, t ∈ [u,a,b] ↔ t ∈ A.walk.support := by
  obtain ⟨L,nd,_,l,ed,mem⟩ := read_polygon A u hu
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,nd,ed,mem⟩

theorem triangle_one_attachment_of_edge (A C : SimpleGraph.Cycle (completeGraph V)) (lA : A.length = 3)
    (a b : V) (ae : s(a,b) ∈ A.edges) (ac : a ∉ C.walk.support) (bc : b ∉ C.walk.support) :
    ∀ x ∈ A.walk.support, x ∈ C.walk.support → ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y := by
  apply TriangleOutside.meets_once {a,b} A C (by simpa using And.intro ac bc) lA
  apply Multiset.card_pos_iff_exists_mem.mpr
  exact ⟨s(a,b),Multiset.mem_filter.mpr ⟨ae,by change a ∈ ({a,b} : Finset V) ∧ b ∈ ({a,b} : Finset V); simp⟩⟩

theorem matching_misses_one (N : Multiset (Sym2 V)) (h : MatchingOrEmpty N) (u a b : V) (ne : a ≠ b) :
    ∃ t, (t = a ∨ t = b) ∧ s(u,t) ∉ N := by
  rcases h with rfl|⟨m,_,_,edge⟩
  · exact ⟨a,.inl rfl,by simp⟩
  by_cases e : m u = a
  · exact ⟨b,.inr rfl,count_eq_zero.mp (by simp [edge,e,ne])⟩
  · exact ⟨a,.inl rfl,count_eq_zero.mp (by simp [edge,e])⟩

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : Family V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (full : covered C + N = allEdges V) :
    ∃ D : Family V, covered D + M = allEdges V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,full_count,full_count]
    simp

end BHP
end

/- PathSwitchStrategy -/
section
namespace BHP.PathSwitchStrategy
open SimpleGraph Multiset OMA.AlspachSwitch

inductive Plan (k : ℕ) where
  | finish (x y z : Fin k) (mid : List (Fin k))
  | switch (u v w : Fin k) (next : Fin k → Plan k)

def Plan.check {k} (l r : Fin k) (m : ℕ) (E : Multiset (Sym2 (Fin k))) : Plan k → Bool
  | .finish a b c mid => decide ([a,b,c].Nodup ∧ (l :: (mid ++ [r])).Nodup ∧
      mid.length = m ∧ E = route a [b,c] a + route l mid r)
  | .switch u v w next => decide (u ≠ v ∧ Outside u v l ∧ Outside u v r ∧ incidence u v w E = 1) &&
      decide (∀ z, z ≠ w → incidence u v z E = 1 →
        (next z).check l r m (E.map (pairSwitch u v w z)) = true)

theorem Plan.sound {k} {V : Type*} [Fintype V] [DecidableEq V] (f : Fin k ↪ V)
    (l r : Fin k) (m : ℕ) (hmLen : 1 ≤ m) (T : List V) (nd : T.Nodup) (fresh : ∀ i, f i ∉ T)
    (p : Plan k) (E : Multiset (Sym2 (Fin k))) (ok : p.check l r m E = true)
    (P : Family V) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (E.map (Sym2.map f) + route (f r) T (f l)) = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = 3 ::ₘ (m + T.length + 2) ::ₘ P.map SimpleGraph.Cycle.length := by
  induction p generalizing E P M with
  | finish a b c mid =>
    obtain ⟨short,long,len,rfl⟩ := of_decide_eq_true ok
    obtain ⟨A,lA,eA⟩ := realize_polygon (f a) ([b,c].map f)
      ((List.nodup_map_iff f.injective).mpr short) (by simp)
    have nl : ((l :: (mid ++ [r])).map f ++ T).Nodup :=
      List.nodup_append.mpr ⟨(List.nodup_map_iff f.injective).mpr long, nd, by
        intro x hx y hy h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact fresh i (h ▸ hy)⟩
    obtain ⟨B,lB,eB⟩ := realize_polygon (f l) (mid.map f ++ f r :: T)
      (by simpa using nl) (by simp; omega)
    refine ⟨A ::ₘ B ::ₘ P,?_,?_⟩
    · rw [Multiset.map_add,map_route,map_route] at full
      simp only [covered,cons_bind] at full ⊢
      rw [eA,eB,route_split]
      convert full using 1
      ac_rfl
    · simp only [map_cons,lA,lB,List.length_map,List.length_cons,List.length_nil,List.length_append,len]
      congr 2
  | switch u v w next ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ne,left,right,hw⟩,valid⟩ := ok
    have out (x) (hx : Outside u v x) : Outside (f u) (f v) (f x) :=
      ⟨fun e => hx.1 (f.injective e),fun e => hx.2 (f.injective e)⟩
    obtain ⟨clear,fixed⟩ := route_avoids_poles T (out r right) (out l left)
      (fun x hx => ⟨fun e => fresh u (e ▸ hx),fun e => fresh v (e ▸ hx)⟩)
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,hQ⟩ := embedded_mixed_switch f u v w ne E hw _
      clear fixed P M hm full
    have good : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm)
      (fun h => h ▸ matchingOrEmpty_map hm _)
    obtain ⟨R,eR,lR⟩ := ih z _ (valid z zw hi) Q N good hQ
    obtain ⟨D,eD,lD⟩ := restore_matching _ M N R hN eR
    exact ⟨D,eD,by rw [lD,lR,lQ]⟩

end BHP.PathSwitchStrategy
end

/- ThreeTriangleGame -/
section
namespace BHP.ThreeTriangle
open SimpleGraph Multiset OMA.AlspachSwitch

abbrev Edges (k : ℕ) := Multiset (Sym2 (Fin k))

inductive Tree (k : ℕ) where
  | finish (a b c d : Fin k) (tail : List (Fin k))
  | switch (u v w : Fin k) (next : Fin k → Tree k)

def Tree.check {k} (E : Edges k) : Tree k → Bool
  | .finish a b c d tail =>
    decide ([a,b,c].Nodup ∧ (d :: tail).Nodup ∧ tail.length = 5 ∧
      E = route a [b,c] a + route d tail d)
  | .switch u v w next => decide (u ≠ v ∧ incidence u v w E = 1) &&
    decide (∀ z, z ≠ w → incidence u v z E = 1 → (next z).check (E.map (pairSwitch u v w z)) = true)

variable {V : Type*} [Fintype V] [DecidableEq V]

def Target (P : Family V) (M : Multiset (Sym2 V)) : Prop :=
  ∃ Q : Family V, covered Q + M = allEdges V ∧
    Q.map SimpleGraph.Cycle.length = 3 ::ₘ 6 ::ₘ P.map SimpleGraph.Cycle.length

theorem Tree.sound {k} (t : Tree k) (f : Fin k ↪ V) (E : Edges k) (ok : t.check E = true)
    (P : Family V) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + E.map (Sym2.map f) = allEdges V) : Target P M := by
  induction t generalizing E P M with
  | finish a b c d tail =>
    obtain ⟨s,l,len,rfl⟩ := of_decide_eq_true ok
    obtain ⟨A,hA,eA⟩ := realize_polygon (f a) ([b,c].map f)
      ((List.nodup_map_iff f.injective).mpr s) (by simp)
    obtain ⟨B,hB,eB⟩ := realize_polygon (f d) (tail.map f) ((List.nodup_map_iff f.injective).mpr l)
      (by simp [len])
    refine ⟨A ::ₘ B ::ₘ P,?_,by simp [hA,hB,len]⟩
    rw [Multiset.map_add,map_route,map_route] at full
    simp only [covered,cons_bind] at full ⊢
    rw [eA,eB]
    convert full using 1
    ac_rfl
  | switch u v w next ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨z,zw,hz,Q,N,hN,_,lQ,eQ⟩ := embedded_mixed_switch f u v w ok.1.1 E ok.1.2 0
      (by simp [incidence]) (by simp) P M hm (by simpa using full)
    have good : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm) (fun h => h ▸ matchingOrEmpty_map hm _)
    obtain ⟨R,eR,lR⟩ := ih z _ (ok.2 z zw hz) Q N good (by simpa using eQ)
    obtain ⟨D,eD,lD⟩ := restore_matching _ M N R hN eR
    exact ⟨D,eD,by rw [lD,lR,lQ]⟩

def Closed {k} (V : Type*) [Fintype V] [DecidableEq V] (E : Edges k) : Prop :=
  ∀ (f : Fin k → V) (P : Family V) (M : Multiset (Sym2 V)), MatchingOrEmpty M →
    (covered P + M) + E.map (Sym2.map f) = allEdges V → Target P M

structure Child (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) where
  size : ℕ
  edges : Edges size
  solved : Closed V edges
  label : Fin size → Fin k

def merge {k} (i j x : Fin k) := if x = j then i else x

def childFits {k} (E : Edges k) : Option (Child V k) → Bool
  | none => false
  | some c => decide (c.edges.map (Sym2.map c.label) = E)

def Simple {k} (E : Edges k) := E.Nodup ∧ ∀ e ∈ E, ¬ e.IsDiag
instance {k} (E : Edges k) : Decidable (Simple E) := by unfold Simple; infer_instance

theorem close {k} (E : Edges k) (t : Tree k) (ok : t.check E = true)
    (row : Fin k → Fin k → Option (Child V k)) (children : ∀ i j : Fin k, i < j →
      let F := E.map (Sym2.map (merge i j))
      Simple F → childFits F (row i j) = true) : Closed V E := by
  intro f P M hm full
  by_cases inject : Function.Injective f
  · exact t.sound ⟨f,inject⟩ E ok P M hm full
  have collision : ∃ i j : Fin k, i < j ∧ f i = f j := by
    simp only [Function.Injective] at inject
    push Not at inject
    obtain ⟨i,j,h,ne⟩ := inject
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · exact ⟨i,j,hlt,h⟩
    · exact ⟨j,i,hlt,h.symm⟩
  obtain ⟨i,j,hij,eq⟩ := collision
  let F := E.map (Sym2.map (merge i j))
  have same : F.map (Sym2.map f) = E.map (Sym2.map f) := by
    simp only [F,Multiset.map_map,Function.comp_def,Sym2.map_map]
    congr 1
    funext x
    apply Sym2.map_congr
    intro a _
    by_cases h : a = j <;> simp [merge,h,eq]
  rw [← same] at full
  have sub : F.map (Sym2.map f) ≤ allEdges V := full ▸ Multiset.le_add_left .. 
  have simple : Simple F := by
    refine ⟨(nodup_of_le sub (completeGraph V).edgeFinset.nodup).of_map _,?_⟩
    intro e he diag
    have mem := Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
    exact (completeGraph V).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) diag.map
  have checked := children i j hij simple
  cases h : row i j with
  | none => simp [h,childFits] at checked
  | some c =>
    have eqF : c.edges.map (Sym2.map c.label) = F := of_decide_eq_true (by simpa only [h,childFits] using checked)
    rw [← eqF,Multiset.map_map] at full
    exact c.solved (f ∘ c.label) P M hm (by simpa only [Function.comp_def,Sym2.map_map] using full)

end BHP.ThreeTriangle
end

/- AttachedTriangleGame -/
section
namespace BHP.AttachedTriangles
open SimpleGraph Multiset OMA.AlspachSwitch PathSwitchStrategy ThreeTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]

def Protected {k : ℕ} {W : Type*} (g : Fin k → W) : Prop :=
  ∀ i j, i.val < 3 → g i = g j → i = j

def Closed {k} [NeZero k] (V : Type*) [Fintype V] [DecidableEq V] (E : Edges k) : Prop :=
  ∀ (g : Fin k → V), Protected g → ∀ T : List V, T.Nodup → (∀ i, g i ∉ T) →
    ∀ (P : Family V) (M : Multiset (Sym2 V)), MatchingOrEmpty M →
    (covered P + M) + (E.map (Sym2.map g) + route (g 2) T (g 0)) = allEdges V →
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = 3 ::ₘ (5+T.length+2) ::ₘ P.map SimpleGraph.Cycle.length

structure Child (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) [NeZero k] where
  size : ℕ
  pos : NeZero size
  edges : Edges size
  solved : @Closed size pos V _ _ edges
  label : Fin size ↪ Fin k
  fixed : ∀ i, i.val < 3 → (label i).val = i.val
  ends : label 0 = 0 ∧ label 2 = 2

def childFits {k} [NeZero k] (E : Edges k) : Option (Child V k) → Bool
  | none => false
  | some c => decide (c.edges.map (Sym2.map c.label) = E)

theorem close {k} [NeZero k] (E : Edges k) (t : Plan k) (ok : t.check 0 2 5 E = true)
    (row : Fin k → Fin k → Option (Child V k)) (children : ∀ i j : Fin k, i < j → 3 ≤ i.val →
      let F := E.map (Sym2.map (merge i j))
      Simple F → childFits F (row i j) = true) : Closed V E := by
  intro f protected' T nd fresh P M hm full
  by_cases inject : Function.Injective f
  · exact t.sound ⟨f,inject⟩ 0 2 5 (by decide) T nd fresh E ok P M hm full
  have collision : ∃ i j : Fin k, i < j ∧ f i = f j := by
    simp only [Function.Injective] at inject
    push Not at inject
    obtain ⟨i,j,h,ne⟩ := inject
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · exact ⟨i,j,hlt,h⟩
    · exact ⟨j,i,hlt,h.symm⟩
  obtain ⟨i,j,hij,eq⟩ := collision
  have hi : 3 ≤ i.val := by
    by_contra! h
    exact hij.ne (protected' i j h eq)
  let F := E.map (Sym2.map (merge i j))
  have same : F.map (Sym2.map f) = E.map (Sym2.map f) := by
    simp only [F,Multiset.map_map,Function.comp_def,Sym2.map_map]
    congr 1
    funext x
    apply Sym2.map_congr
    intro a _
    by_cases h : a = j <;> simp [merge,h,eq]
  rw [← same] at full
  have sub : F.map (Sym2.map f) ≤ allEdges V := by
    rw [← full]
    exact (Multiset.le_add_right ..).trans (Multiset.le_add_left ..)
  have simple : Simple F := by
    refine ⟨(nodup_of_le sub (completeGraph V).edgeFinset.nodup).of_map _,?_⟩
    intro e he diag
    have mem := Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
    exact (completeGraph V).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) diag.map
  have checked := children i j hij hi simple
  cases h : row i j with
  | none => simp [h,childFits] at checked
  | some c =>
    have eqF : c.edges.map (Sym2.map c.label) = F := of_decide_eq_true (by simpa only [h,childFits] using checked)
    rw [← eqF,Multiset.map_map] at full
    apply c.solved (f ∘ c.label) (fun a b ha e => c.label.injective
      (protected' _ _ (by rw [c.fixed a ha]; exact ha) e)) T nd (fun i => fresh (c.label i)) P M hm
    simpa only [Function.comp_def,Sym2.map_map,c.ends.1,c.ends.2] using full

end BHP.AttachedTriangles
end

/- AttachedTriangleCertificates -/
section
namespace BHP.AttachedTriangles
open SimpleGraph Multiset OMA.AlspachSwitch PathSwitchStrategy ThreeTriangle
variable (V : Type*) [Fintype V] [DecidableEq V]

def chainEdges : Edges 8 := route 3 [4,5] 3 + route 5 [6,7] 5 + route 0 [3,1] 2
private def chainPlan : Plan 8 :=
  .switch 6 1 3 (fun i => if i = 5 then .finish 3 4 5 [3, 6, 7, 5, 1] else if i = 7 then .finish 3 4 5 [3, 6, 5, 7, 1] else .finish 3 5 6 [3, 4, 5, 7, 6])
private def chainRow : Fin 8 → Fin 8 → Option (BHP.AttachedTriangles.Child V 8)
  | _, _ => none
set_option maxHeartbeats 3200000 in
theorem chainClosed : BHP.AttachedTriangles.Closed V chainEdges :=
  BHP.AttachedTriangles.close _ chainPlan (by decide) (chainRow V) (of_decide_eq_true rfl)

def all_shareEdges : Edges 8 := route 3 [4,5] 3 + route 3 [6,7] 3 + route 0 [3,1] 2
private def all_sharePlan : Plan 8 :=
  .switch 3 4 6 (fun i => if i = 7 then .switch 6 1 3 (fun i => if i = 4 then .finish 3 4 5 [3, 6, 7, 4, 1] else if i = 7 then .finish 3 4 5 [3, 6, 4, 7, 1] else .finish 3 4 6 [3, 5, 4, 7, 6]) else if i = 0 then .finish 3 4 5 [4, 6, 7, 3, 1] else .finish 3 4 5 [3, 7, 6, 4, 1])
private def all_shareRow : Fin 8 → Fin 8 → Option (BHP.AttachedTriangles.Child V 8)
  | _, _ => none
set_option maxHeartbeats 3200000 in
theorem all_shareClosed : BHP.AttachedTriangles.Closed V all_shareEdges :=
  BHP.AttachedTriangles.close _ all_sharePlan (by decide) (all_shareRow V) (of_decide_eq_true rfl)

def triangle_meetsEdges : Edges 9 := route 3 [4,5] 3 + route 6 [7,8] 6 + route 0 [3,1] 2
private def triangle_meetsPlan : Plan 9 :=
  .switch 6 1 3 (fun i => if i = 7 then .finish 3 4 5 [3, 6, 8, 7, 1] else if i = 8 then .finish 3 4 5 [3, 6, 7, 8, 1] else .switch 3 7 4 (fun i => if i = 5 then .switch 3 4 5 (fun i => if i = 6 then .finish 4 6 7 [3, 5, 7, 8, 6] else if i = 7 then .finish 3 6 7 [3, 5, 7, 8, 6] else .finish 6 7 8 [4, 7, 5, 3, 6]) else if i = 8 then .finish 3 6 8 [3, 5, 4, 7, 6] else .finish 6 7 8 [7, 4, 5, 3, 6]))
private def triangle_meetsRow : Fin 9 → Fin 9 → Option (BHP.AttachedTriangles.Child V 9)
  | 3, 6 => some ⟨8,by infer_instance,all_shareEdges,all_shareClosed V,⟨![0,1,2,3,4,5,7,8],by decide⟩,by decide,by decide⟩
  | 3, 7 => some ⟨8,by infer_instance,all_shareEdges,all_shareClosed V,⟨![0,1,2,3,4,5,6,8],by decide⟩,by decide,by decide⟩
  | 3, 8 => some ⟨8,by infer_instance,all_shareEdges,all_shareClosed V,⟨![0,1,2,3,4,5,6,7],by decide⟩,by decide,by decide⟩
  | 4, 6 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,5,4,7,8],by decide⟩,by decide,by decide⟩
  | 4, 7 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,5,4,6,8],by decide⟩,by decide,by decide⟩
  | 4, 8 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,5,4,6,7],by decide⟩,by decide,by decide⟩
  | 5, 6 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,4,5,7,8],by decide⟩,by decide,by decide⟩
  | 5, 7 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,4,5,6,8],by decide⟩,by decide,by decide⟩
  | 5, 8 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,4,5,6,7],by decide⟩,by decide,by decide⟩
  | _, _ => none
set_option maxHeartbeats 3200000 in
theorem triangle_meetsClosed : BHP.AttachedTriangles.Closed V triangle_meetsEdges :=
  BHP.AttachedTriangles.close _ triangle_meetsPlan (by decide) (triangle_meetsRow V) (of_decide_eq_true rfl)

def triangles_meetEdges : Edges 9 := route 4 [5,6] 4 + route 4 [7,8] 4 + route 0 [3,1] 2
private def triangles_meetPlan : Plan 9 :=
  .switch 3 5 4 (fun i => if i = 6 then .switch 7 1 3 (fun i => if i = 4 then .finish 3 4 6 [3, 7, 8, 4, 1] else if i = 8 then .finish 3 4 6 [3, 7, 4, 8, 1] else .finish 3 4 7 [3, 6, 4, 8, 7]) else if i = 0 then .finish 4 7 8 [5, 6, 4, 3, 1] else .finish 4 7 8 [3, 4, 6, 5, 1])
private def triangles_meetRow : Fin 9 → Fin 9 → Option (BHP.AttachedTriangles.Child V 9)
  | 3, 4 => some ⟨8,by infer_instance,all_shareEdges,all_shareClosed V,⟨![0,1,2,3,5,6,7,8],by decide⟩,by decide,by decide⟩
  | 3, 5 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,6,4,7,8],by decide⟩,by decide,by decide⟩
  | 3, 6 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,5,4,7,8],by decide⟩,by decide,by decide⟩
  | 3, 7 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,8,4,5,6],by decide⟩,by decide,by decide⟩
  | 3, 8 => some ⟨8,by infer_instance,chainEdges,chainClosed V,⟨![0,1,2,3,7,4,5,6],by decide⟩,by decide,by decide⟩
  | _, _ => none
set_option maxHeartbeats 3200000 in
theorem triangles_meetClosed : BHP.AttachedTriangles.Closed V triangles_meetEdges :=
  BHP.AttachedTriangles.close _ triangles_meetPlan (by decide) (triangles_meetRow V) (of_decide_eq_true rfl)

def disjointEdges : Edges 10 := route 4 [5,6] 4 + route 7 [8,9] 7 + route 0 [3,1] 2
private def disjointPlan : Plan 10 :=
  .switch 3 4 5 (fun i => if i = 6 then .switch 7 1 3 (fun i => if i = 8 then .finish 3 5 6 [3, 7, 9, 8, 1] else if i = 9 then .finish 3 5 6 [3, 7, 8, 9, 1] else .switch 3 8 5 (fun i => if i = 6 then .switch 3 5 6 (fun i => if i = 7 then .finish 5 7 8 [3, 6, 8, 9, 7] else if i = 8 then .finish 3 7 8 [3, 6, 8, 9, 7] else .finish 7 8 9 [5, 8, 6, 3, 7]) else if i = 9 then .finish 3 7 9 [3, 6, 5, 8, 7] else .finish 7 8 9 [8, 5, 6, 3, 7])) else if i = 0 then .finish 7 8 9 [4, 6, 5, 3, 1] else .finish 7 8 9 [3, 5, 6, 4, 1])
private def disjointRow : Fin 10 → Fin 10 → Option (BHP.AttachedTriangles.Child V 10)
  | 3, 4 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,5,6,7,8,9],by decide⟩,by decide,by decide⟩
  | 3, 5 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,4,6,7,8,9],by decide⟩,by decide,by decide⟩
  | 3, 6 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,4,5,7,8,9],by decide⟩,by decide,by decide⟩
  | 3, 7 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,8,9,4,5,6],by decide⟩,by decide,by decide⟩
  | 3, 8 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,7,9,4,5,6],by decide⟩,by decide,by decide⟩
  | 3, 9 => some ⟨9,by infer_instance,triangle_meetsEdges,triangle_meetsClosed V,⟨![0,1,2,3,7,8,4,5,6],by decide⟩,by decide,by decide⟩
  | 4, 7 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,4,5,6,8,9],by decide⟩,by decide,by decide⟩
  | 4, 8 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,4,5,6,7,9],by decide⟩,by decide,by decide⟩
  | 4, 9 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,4,5,6,7,8],by decide⟩,by decide,by decide⟩
  | 5, 7 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,5,4,6,8,9],by decide⟩,by decide,by decide⟩
  | 5, 8 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,5,4,6,7,9],by decide⟩,by decide,by decide⟩
  | 5, 9 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,5,4,6,7,8],by decide⟩,by decide,by decide⟩
  | 6, 7 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,6,4,5,8,9],by decide⟩,by decide,by decide⟩
  | 6, 8 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,6,4,5,7,9],by decide⟩,by decide,by decide⟩
  | 6, 9 => some ⟨9,by infer_instance,triangles_meetEdges,triangles_meetClosed V,⟨![0,1,2,3,6,4,5,7,8],by decide⟩,by decide,by decide⟩
  | _, _ => none
set_option maxHeartbeats 3200000 in
theorem disjointClosed : BHP.AttachedTriangles.Closed V disjointEdges :=
  BHP.AttachedTriangles.close _ disjointPlan (by decide) (disjointRow V) (of_decide_eq_true rfl)

end BHP.AttachedTriangles
end

/- ThreeTriangleCertificates -/
section
namespace BHP.ThreeTriangle
open SimpleGraph Multiset OMA.AlspachSwitch
variable (V : Type*) [Fintype V] [DecidableEq V]

def edgesRing : Edges 6 := route 0 [1,2] 0 + route 0 [3,4] 0 + route 1 [3,5] 1
private def treeRing : Tree 6 :=
  .finish 0 1 3 0 [4, 3, 5, 1, 2]
private def rowRing : Fin 6 → Fin 6 → Option (Child V 6)
  | _, _ => none
theorem closedRing : Closed V edgesRing :=
  close _ treeRing (by decide) (rowRing V) (of_decide_eq_true rfl)

def edgesFlower : Edges 7 := route 0 [1,2] 0 + route 0 [3,4] 0 + route 0 [5,6] 0
private def treeFlower : Tree 7 :=
  .switch 0 1 3 (fun i => if i = 4 then .switch 3 5 0 (fun i => if i = 1 then .finish 0 1 2 0 [3, 4, 1, 5, 6] else if i = 4 then .finish 0 1 2 0 [3, 1, 4, 5, 6] else .finish 0 1 3 0 [6, 3, 4, 1, 2]) else if i = 5 then .finish 0 1 2 0 [4, 3, 1, 5, 6] else .finish 0 1 2 0 [4, 3, 1, 6, 5])
private def rowFlower : Fin 7 → Fin 7 → Option (Child V 7)
  | _, _ => none
theorem closedFlower : Closed V edgesFlower :=
  close _ treeFlower (by decide) (rowFlower V) (of_decide_eq_true rfl)

def edgesChain : Edges 7 := route 0 [1,2] 0 + route 0 [3,4] 0 + route 4 [5,6] 4
private def treeChain : Tree 7 :=
  .switch 1 5 0 (fun i => if i = 2 then .finish 0 4 5 0 [3, 4, 6, 5, 2] else if i = 4 then .finish 0 3 4 0 [2, 1, 4, 6, 5] else .finish 0 3 4 0 [2, 1, 6, 4, 5])
private def rowChain : Fin 7 → Fin 7 → Option (Child V 7)
  | 1, 5 => some ⟨6,edgesRing,closedRing V,![0,1,2,4,3,6]⟩
  | 1, 6 => some ⟨6,edgesRing,closedRing V,![0,1,2,4,3,5]⟩
  | 2, 5 => some ⟨6,edgesRing,closedRing V,![0,2,1,4,3,6]⟩
  | 2, 6 => some ⟨6,edgesRing,closedRing V,![0,2,1,4,3,5]⟩
  | _, _ => none
theorem closedChain : Closed V edgesChain :=
  close _ treeChain (by decide) (rowChain V) (of_decide_eq_true rfl)

def edgesPair : Edges 8 := route 0 [1,2] 0 + route 0 [3,4] 0 + route 5 [6,7] 5
private def treePair : Tree 8 :=
  .switch 1 5 0 (fun i => if i = 2 then .switch 3 6 0 (fun i => if i = 4 then .finish 0 5 6 0 [4, 6, 7, 5, 2] else if i = 5 then .finish 0 2 5 0 [4, 3, 5, 7, 6] else .finish 0 2 5 0 [4, 3, 7, 5, 6]) else if i = 6 then .finish 0 3 4 0 [2, 1, 6, 7, 5] else .finish 0 3 4 0 [2, 1, 7, 6, 5])
private def rowPair : Fin 8 → Fin 8 → Option (Child V 8)
  | 0, 5 => some ⟨7,edgesFlower,closedFlower V,![0,1,2,3,4,6,7]⟩
  | 0, 6 => some ⟨7,edgesFlower,closedFlower V,![0,1,2,3,4,5,7]⟩
  | 0, 7 => some ⟨7,edgesFlower,closedFlower V,![0,1,2,3,4,5,6]⟩
  | 1, 5 => some ⟨7,edgesChain,closedChain V,![0,3,4,2,1,6,7]⟩
  | 1, 6 => some ⟨7,edgesChain,closedChain V,![0,3,4,2,1,5,7]⟩
  | 1, 7 => some ⟨7,edgesChain,closedChain V,![0,3,4,2,1,5,6]⟩
  | 2, 5 => some ⟨7,edgesChain,closedChain V,![0,3,4,1,2,6,7]⟩
  | 2, 6 => some ⟨7,edgesChain,closedChain V,![0,3,4,1,2,5,7]⟩
  | 2, 7 => some ⟨7,edgesChain,closedChain V,![0,3,4,1,2,5,6]⟩
  | 3, 5 => some ⟨7,edgesChain,closedChain V,![0,1,2,4,3,6,7]⟩
  | 3, 6 => some ⟨7,edgesChain,closedChain V,![0,1,2,4,3,5,7]⟩
  | 3, 7 => some ⟨7,edgesChain,closedChain V,![0,1,2,4,3,5,6]⟩
  | 4, 5 => some ⟨7,edgesChain,closedChain V,![0,1,2,3,4,6,7]⟩
  | 4, 6 => some ⟨7,edgesChain,closedChain V,![0,1,2,3,4,5,7]⟩
  | 4, 7 => some ⟨7,edgesChain,closedChain V,![0,1,2,3,4,5,6]⟩
  | _, _ => none
set_option maxHeartbeats 2500000 in
theorem closedPair : Closed V edgesPair :=
  close _ treePair (by decide) (rowPair V) (of_decide_eq_true rfl)

def edgesDisjoint : Edges 9 := route 0 [1,2] 0 + route 3 [4,5] 3 + route 6 [7,8] 6
private def treeDisjoint : Tree 9 :=
  .switch 0 3 1 (fun i => if i = 2 then .switch 1 6 2 (fun i => if i = 3 then .switch 4 7 3 (fun i => if i = 5 then .finish 3 6 7 2 [3, 5, 7, 8, 6] else if i = 6 then .finish 2 3 6 3 [7, 8, 6, 4, 5] else .finish 2 3 6 3 [7, 6, 8, 4, 5]) else if i = 7 then .finish 3 4 5 1 [7, 8, 6, 2, 3] else .finish 3 4 5 1 [8, 7, 6, 2, 3]) else if i = 4 then .finish 6 7 8 0 [4, 5, 3, 1, 2] else .finish 6 7 8 0 [2, 1, 3, 4, 5])
private def rowDisjoint : Fin 9 → Fin 9 → Option (Child V 9)
  | 0, 3 => some ⟨8,edgesPair,closedPair V,![0,1,2,4,5,6,7,8]⟩
  | 0, 4 => some ⟨8,edgesPair,closedPair V,![0,1,2,3,5,6,7,8]⟩
  | 0, 5 => some ⟨8,edgesPair,closedPair V,![0,1,2,3,4,6,7,8]⟩
  | 0, 6 => some ⟨8,edgesPair,closedPair V,![0,1,2,7,8,3,4,5]⟩
  | 0, 7 => some ⟨8,edgesPair,closedPair V,![0,1,2,6,8,3,4,5]⟩
  | 0, 8 => some ⟨8,edgesPair,closedPair V,![0,1,2,6,7,3,4,5]⟩
  | 1, 3 => some ⟨8,edgesPair,closedPair V,![1,0,2,4,5,6,7,8]⟩
  | 1, 4 => some ⟨8,edgesPair,closedPair V,![1,0,2,3,5,6,7,8]⟩
  | 1, 5 => some ⟨8,edgesPair,closedPair V,![1,0,2,3,4,6,7,8]⟩
  | 1, 6 => some ⟨8,edgesPair,closedPair V,![1,0,2,7,8,3,4,5]⟩
  | 1, 7 => some ⟨8,edgesPair,closedPair V,![1,0,2,6,8,3,4,5]⟩
  | 1, 8 => some ⟨8,edgesPair,closedPair V,![1,0,2,6,7,3,4,5]⟩
  | 2, 3 => some ⟨8,edgesPair,closedPair V,![2,0,1,4,5,6,7,8]⟩
  | 2, 4 => some ⟨8,edgesPair,closedPair V,![2,0,1,3,5,6,7,8]⟩
  | 2, 5 => some ⟨8,edgesPair,closedPair V,![2,0,1,3,4,6,7,8]⟩
  | 2, 6 => some ⟨8,edgesPair,closedPair V,![2,0,1,7,8,3,4,5]⟩
  | 2, 7 => some ⟨8,edgesPair,closedPair V,![2,0,1,6,8,3,4,5]⟩
  | 2, 8 => some ⟨8,edgesPair,closedPair V,![2,0,1,6,7,3,4,5]⟩
  | 3, 6 => some ⟨8,edgesPair,closedPair V,![3,4,5,7,8,0,1,2]⟩
  | 3, 7 => some ⟨8,edgesPair,closedPair V,![3,4,5,6,8,0,1,2]⟩
  | 3, 8 => some ⟨8,edgesPair,closedPair V,![3,4,5,6,7,0,1,2]⟩
  | 4, 6 => some ⟨8,edgesPair,closedPair V,![4,3,5,7,8,0,1,2]⟩
  | 4, 7 => some ⟨8,edgesPair,closedPair V,![4,3,5,6,8,0,1,2]⟩
  | 4, 8 => some ⟨8,edgesPair,closedPair V,![4,3,5,6,7,0,1,2]⟩
  | 5, 6 => some ⟨8,edgesPair,closedPair V,![5,3,4,7,8,0,1,2]⟩
  | 5, 7 => some ⟨8,edgesPair,closedPair V,![5,3,4,6,8,0,1,2]⟩
  | 5, 8 => some ⟨8,edgesPair,closedPair V,![5,3,4,6,7,0,1,2]⟩
  | _, _ => none
set_option maxHeartbeats 2500000 in
theorem closedDisjoint : Closed V edgesDisjoint :=
  close _ treeDisjoint (by decide) (rowDisjoint V) (of_decide_eq_true rfl)

end BHP.ThreeTriangle
end

/- ThreeTriangleTransfer -/
section
namespace BHP.ThreeTriangle
open SimpleGraph Multiset OMA.AlspachSwitch

private theorem triangle_word {V : Type*} [DecidableEq V] (C : SimpleGraph.Cycle (completeGraph V))
    (len : C.length = 3) : ∃ x y, (C.edges : Multiset (Sym2 V)) = route C.base [x,y] C.base := by
  obtain ⟨L,_,_,l,ed,_⟩ := read_polygon C C.base C.walk.start_mem_support
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,ed⟩

theorem join_three_triangles {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (la : A.length = 3) (lb : B.length = 3)
    (lc : C.length = 3) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges V) : Target P M := by
  obtain ⟨a,b,ea⟩ := triangle_word A la
  obtain ⟨c,d,eb⟩ := triangle_word B lb
  obtain ⟨e,f,ec⟩ := triangle_word C lc
  let g : Fin 9 → V := ![A.base,a,b,B.base,c,d,C.base,e,f]
  apply closedDisjoint V g P M hm
  rw [edgesDisjoint,Multiset.map_add,Multiset.map_add,map_route,map_route,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [ea,eb,ec] at full
  change _ + (route A.base [a,b] A.base + route B.base [c,d] B.base + route C.base [e,f] C.base) = _
  convert full using 1
  ac_rfl

end BHP.ThreeTriangle
end

/- SingleAttachment -/
section
namespace BHP.AttachedTriangles
open SimpleGraph Multiset OMA.AlspachSwitch

private theorem read_triangle {V : Type*} [DecidableEq V] (C : SimpleGraph.Cycle (completeGraph V))
    (len : C.length = 3) : ∃ a b, (C.edges : Multiset (Sym2 V)) = route C.base [a,b] C.base ∧
      ∀ t, t ∈ [C.base,a,b] ↔ t ∈ C.walk.support := by
  obtain ⟨L,_,_,l,e,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,e,mem⟩

theorem complete_single_attachment {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (ta : A.length = 3) (tb : B.length = 3)
    (y : V) (yc : y ∈ C.walk.support)
    (only : ∀ t, t ∈ A.walk.support ∨ t ∈ B.walk.support → t ∈ C.walk.support → t = y)
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = 3 ::ₘ (C.length+3) ::ₘ P.map SimpleGraph.Cycle.length := by
  by_cases triC : C.length = 3
  · simpa [triC,ThreeTriangle.Target] using
      ThreeTriangle.join_three_triangles P A B C ta tb triC M matchOK full
  obtain ⟨a,b,eA,mA⟩ := read_triangle A ta
  obtain ⟨c,d,eB,mB⟩ := read_triangle B tb
  obtain ⟨L,nd,sz,len,ed,mem⟩ := read_polygon C y yc
  obtain ⟨z,r,S,rfl⟩ : ∃ z r S, L = z :: r :: S := by
    cases L with
    | nil => simp at sz
    | cons z L =>
      cases L with
      | nil => simp at sz
      | cons r S => exact ⟨z,r,S,rfl⟩
  obtain ⟨l,T,eq⟩ := List.exists_cons_of_ne_nil
    (show S.reverse ≠ [] by simp; rintro rfl; simp at len; omega)
  have es : S = T.reverse ++ [l] := by simpa using congrArg List.reverse eq
  subst S
  let R := T.reverse
  have nd' : [y,z,r,l].Nodup ∧ ∀ x ∈ [y,z,r,l], x ∉ R := by
    simp [List.nodup_append,List.nodup_cons,R] at nd ⊢
    grind
  have rnodup : R.Nodup := by simp [List.nodup_append,List.nodup_cons,R] at nd ⊢; tauto
  have away (u : V) (h : u ∈ [A.base,a,b] ∨ u ∈ [B.base,c,d]) :
      u ≠ l ∧ u ≠ z ∧ u ≠ r ∧ u ∉ R := by
    have on := only u (h.imp (mA u).mp (mB u).mp)
    have req (v) (hv : v ∈ z :: r :: (R ++ [l])) : u = v → v = y :=
      fun e => e ▸ on ((mem u).mp (e ▸ List.mem_cons_of_mem y hv))
    have nl := req l (by simp)
    have nz := req z (by simp)
    have nr := req r (by simp)
    have nyR := nd'.2 y (by simp)
    have uR (hu : u ∈ R) : u = y := req u (by simp [hu]) rfl
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd'
    grind
  let g : Fin 10 → V := ![l,z,r,y,A.base,a,b,B.base,c,d]
  have hx := away A.base (Or.inl (by simp))
  have ha := away a (Or.inl (by simp))
  have hb := away b (Or.inl (by simp))
  have hy := away B.base (Or.inr (by simp))
  have hc := away c (Or.inr (by simp))
  have hd := away d (Or.inr (by simp))
  have prot : Protected g := by
    intro i j hi eq
    have pairs := nd'.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at pairs
    obtain h|h|h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals subst i; fin_cases j <;> simp [g] at eq ⊢ <;> grind
  have fresh : ∀ i, g i ∉ R := by
    intro i
    fin_cases i
    · exact nd'.2 l (by simp)
    · exact nd'.2 z (by simp)
    · exact nd'.2 r (by simp)
    · exact nd'.2 y (by simp)
    · exact hx.2.2.2
    · exact ha.2.2.2
    · exact hb.2.2.2
    · exact hy.2.2.2
    · exact hc.2.2.2
    · exact hd.2.2.2
  have start : (covered P + M) + (disjointEdges.map (Sym2.map g) + route (g 2) R (g 0)) = allEdges V := by
    rw [disjointEdges,Multiset.map_add,Multiset.map_add,map_route,map_route,map_route]
    simp only [covered,cons_bind] at full ⊢
    rw [eA,eB,ed] at full
    change _ + ((route A.base [a,b] A.base + route B.base [c,d] B.base + route l [y,z] r) +
      route r R l) = _
    have edges : route y (z :: r :: (R ++ [l])) y = route l [y,z] r + route r R l := by
      simp only [route,route_split r l y R [],← singleton_add]
      ac_rfl
    rw [edges] at full
    convert full using 1
    ac_rfl
  obtain ⟨Q,he,hQ⟩ := disjointClosed V g prot R rnodup fresh P M matchOK start
  refine ⟨Q,he,hQ.trans ?_⟩
  simp only [List.length_cons,List.length_append,List.length_nil,List.length_reverse] at len
  have l : 5 + R.length + 2 = C.length + 3 := by simp [R]; omega
  rw [l]

end BHP.AttachedTriangles
end

/- DoubleAttachment -/
section
namespace BHP.AttachedTriangles
open SimpleGraph Multiset OMA.AlspachSwitch

theorem complete_double_attachment {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (ta : A.length = 3) (tb : B.length = 3)
    (w y z : V) (wa : w ∈ A.walk.support) (wc : w ∈ C.walk.support) (yc : y ∈ C.walk.support)
    (apart : w ≠ y)
    (oneA : ∀ t ∈ A.walk.support, t ∈ C.walk.support → t = w)
    (oneB : ∀ t ∈ B.walk.support, t ∈ C.walk.support → t = y)
    (za : z ∉ A.walk.support) (zb : z ∉ B.walk.support) (zc : z ∉ C.walk.support)
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = 3 ::ₘ (C.length+3) ::ₘ P.map SimpleGraph.Cycle.length := by
  obtain ⟨Aword,ndA,_,lenA,eA,mA⟩ := read_polygon A w wa
  obtain ⟨a,b,rfl⟩ : ∃ a b, Aword = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two Aword (by omega)⟩
  obtain ⟨Cword,ndC,sz,lenC,eC,mC⟩ := read_polygon C w wc
  obtain ⟨p,S,rfl⟩ := List.exists_cons_of_ne_nil (show Cword ≠ [] by rintro rfl; simp at sz)
  obtain ⟨q,T,eq⟩ := List.exists_cons_of_ne_nil
    (show S.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have es : S = T.reverse ++ [q] := by simpa using congrArg List.reverse eq
  subst S
  let R := T.reverse
  have ac : a ∉ C.walk.support := fun h => (List.nodup_cons.mp ndA).1
    ((oneA a ((mA a).mp (by simp)) h) ▸ (by simp : a ∈ [a,b]))
  have bc : b ∉ C.walk.support := fun h => (List.nodup_cons.mp ndA).1
    ((oneA b ((mA b).mp (by simp)) h) ▸ (by simp : b ∈ [a,b]))
  have named : [w,z,a,b,p,q].Nodup ∧ ∀ x ∈ [w,z,a,b,p,q], x ∉ R := by
    have aC := mt (mC a).mp ac
    have bC := mt (mC b).mp bc
    have zC := mt (mC z).mp zc
    have zA := mt (mA z).mp za
    clear * - ndA ndC aC bC zC zA
    simp [List.nodup_cons,List.nodup_append,R] at *
    grind
  let f : Fin 6 ↪ V := ⟨[w,z,a,b,p,q].get,named.1.injective_get⟩
  have nr : R.Nodup := by simp [R,List.nodup_cons,List.nodup_append] at ndC ⊢; tauto
  have edgesC : (C.edges : Multiset (Sym2 V)) = route q [w] p + route p R q := by
    rw [eC]
    change route w (p :: (R ++ [q])) w = _
    simp only [route,route_split p q w R [],← singleton_add]
    ac_rfl
  obtain ⟨D,_,_,_,eB,mB⟩ := read_polygon B B.base B.walk.start_mem_support
  have outside (t) (ht : t ∈ B.walk.support) : Outside (f 0) (f 1) t := by
    change Outside w z t
    exact ⟨fun eq => apart (oneB w (eq ▸ ht) wc),fun eq => zb (eq ▸ ht)⟩
  have ob := outside _ B.walk.start_mem_support
  obtain ⟨clear,fixed⟩ := route_avoids_poles D ob ob
    (fun t h => outside _ ((mB _).mp (List.mem_cons_of_mem _ h)))
  have core (i : Fin 6) : (TriangleDetach.joinCore i 0).map (Sym2.map f) =
      route (f i) [a,b] (f i) + route q [w] p := by
    rw [TriangleDetach.joinCore,Multiset.map_add,map_route,map_route]
    rfl
  obtain ⟨N,hN,done|move⟩ := TriangleDetach.join_or_relocate f 0 (.inl rfl) R nr
    (fun i => named.2 _ (List.get_mem [w,z,a,b,p,q] i)) P M (B.edges : Multiset (Sym2 V)) matchOK
    (eB ▸ clear) (eB ▸ fixed) (by
      rw [core]
      simp only [covered,cons_bind] at full ⊢
      rw [eA,edgesC] at full
      change _ + ((route w [a,b] w + route q [w] p) + (route p R q + _)) = _
      convert full using 1
      ac_rfl)
  · obtain ⟨S,eS,lS⟩ := done
    have complete : covered (B ::ₘ S) + N = allEdges V := by
      simp only [covered,cons_bind] at eS ⊢
      convert eS using 1
      ac_rfl
    obtain ⟨Q,hQ,lQ⟩ := restore_matching _ M N _ hN complete
    refine ⟨Q,hQ,lQ.trans ?_⟩
    simp only [map_cons,tb,lS]
    have l : C.length + 3 = R.length + 6 := by simp [R] at lenC ⊢; omega
    rw [l]
  · obtain ⟨S,_,lS,eS⟩ := move
    obtain ⟨A',lA',eA'⟩ := realize_polygon z [a,b] (by
      have h := named.1; simp [List.nodup_cons] at h ⊢; tauto) (by simp)
    have on (t) (ht : t ∈ A'.walk.support) : t = z ∨ t = a ∨ t = b := by
      obtain ⟨e,em,mem⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil A'.isCycle.not_nil).mp ht
      change e ∈ (A'.edges : Multiset (Sym2 V)) at em
      rw [eA'] at em
      simp only [route,mem_cons,mem_singleton] at em
      rcases em with rfl|rfl|rfl <;> simp only [Sym2.mem_iff] at mem <;> tauto
    have good : MatchingOrEmpty N := hN.elim (fun h => h ▸ matchOK) (fun h => h ▸ matchingOrEmpty_map matchOK _)
    obtain ⟨R',hR,lR⟩ := complete_single_attachment S A' B C (by simpa using lA') tb y yc (by
      intro t h hc
      rcases h with h|h
      · rcases on _ h with rfl|rfl|rfl <;> contradiction
      · exact oneB t h hc) N good (by
        rw [core] at eS
        simp only [covered,cons_bind] at eS ⊢
        rw [eA',edgesC]
        change _ + ((route z [a,b] z + route q [w] p) + (route p R q + _)) = _ at eS
        convert eS using 1
        ac_rfl)
    obtain ⟨Q,hQ,lQ⟩ := restore_matching _ M N R' hN hR
    exact ⟨Q,hQ,by rw [lQ,lR,lS]⟩

end BHP.AttachedTriangles
end

/- TwoTrianglesAndCycle -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch AttachedTriangles

theorem two_triangles_and_cycle {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (ta : A.length = 3) (tb : B.length = 3)
    (oneA : ∀ x ∈ A.walk.support, x ∈ C.walk.support →
      ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y)
    (oneB : ∀ x ∈ B.walk.support, x ∈ C.walk.support →
      ∀ y ∈ B.walk.support, y ∈ C.walk.support → x = y)
    (room : C.length + 4 ≤ Fintype.card V)
    (boundary : C.length + 4 = Fintype.card V → ∃ t, t ∈ A.walk.support ∧ t ∈ B.walk.support)
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = 3 ::ₘ (C.length+3) ::ₘ P.map SimpleGraph.Cycle.length := by
  classical
  by_cases single : ∃ y ∈ C.walk.support, ∀ t, t ∈ A.walk.support ∨ t ∈ B.walk.support →
      t ∈ C.walk.support → t = y
  · obtain ⟨y,hy,h⟩ := single
    exact complete_single_attachment P A B C ta tb y hy h M matchOK full
  have choosePoint (D : SimpleGraph.Cycle (completeGraph V))
      (one : ∀ x ∈ D.walk.support, x ∈ C.walk.support →
        ∀ y ∈ D.walk.support, y ∈ C.walk.support → x = y) :
      ∃ y ∈ C.walk.support, ∀ t ∈ D.walk.support, t ∈ C.walk.support → t = y := by
    by_cases hit : ∃ y, y ∈ D.walk.support ∧ y ∈ C.walk.support
    · obtain ⟨y,hy,hc⟩ := hit
      exact ⟨y,hc,fun t ht ct => one t ht ct y hy hc⟩
    · exact ⟨C.base,C.walk.start_mem_support,fun t ht hc => (hit ⟨t,ht,hc⟩).elim⟩
  obtain ⟨w,wc,aw⟩ := choosePoint A oneA
  obtain ⟨y,yc,by'⟩ := choosePoint B oneB
  have apart : w ≠ y := by
    rintro rfl
    exact single ⟨w,wc,fun t h hc => h.elim (fun a => aw t a hc) (fun b => by' t b hc)⟩
  have wa : w ∈ A.walk.support := by
    by_contra h
    exact single ⟨y,yc,fun t hs hc => hs.elim (fun a => (h (aw t a hc ▸ a)).elim) (fun b => by' t b hc)⟩
  have yb : y ∈ B.walk.support := by
    by_contra h
    exact single ⟨w,wc,fun t hs hc => hs.elim (fun a => aw t a hc) (fun b => (h (by' t b hc ▸ b)).elim)⟩
  let U := C.walk.support.toFinset
  let SA := A.walk.support.toFinset
  let SB := B.walk.support.toFinset
  have aPos : 0 < (SA ∩ U).card := Finset.card_pos.mpr ⟨w,Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr wa,List.mem_toFinset.mpr wc⟩⟩
  have bPos : 0 < (SB ∩ U).card := Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr yb,List.mem_toFinset.mpr yc⟩⟩
  have sizeA : SA.card = 3 := (TriangleOutside.support_size A).trans ta
  have sizeB : SB.card = 3 := (TriangleOutside.support_size B).trans tb
  have sizeU : U.card = C.length := TriangleOutside.support_size C
  have aBound := Finset.card_sdiff_add_card_inter SA U
  have bBound := Finset.card_sdiff_add_card_inter SB U
  have union := Finset.card_union_add_card_inter (SA \ U) (SB \ U)
  have enough : ((SA \ U) ∪ (SB \ U)).card < Uᶜ.card := by
    rw [Finset.card_compl,sizeU]
    by_cases edge : C.length + 4 = Fintype.card V
    · obtain ⟨v,va,vb⟩ := boundary edge
      have vu : v ∉ C.walk.support := fun h => apart ((aw v va h).symm.trans (by' v vb h))
      have hit : v ∈ (SA \ U) ∩ (SB \ U) := by simp [SA,SB,U,va,vb,vu]
      have pos := Finset.card_pos.mpr ⟨v,hit⟩
      omega
    · omega
  obtain ⟨z,hz,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card enough
  have zc : z ∉ C.walk.support := by simpa [U] using hz
  have a : z ∉ A.walk.support := fun h => miss (Finset.mem_union_left _ (by simp [SA,U,h,zc]))
  have b : z ∉ B.walk.support := fun h => miss (Finset.mem_union_right _ (by simp [SB,U,h,zc]))
  exact complete_double_attachment P A B C ta tb w y z wa wc yc apart aw by' a b zc M matchOK full

end BHP
end

/- DisjointTriangleAddThree -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem disjoint_triangle_add_three {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (C H : SimpleGraph.Cycle (completeGraph V)) (tri : ∀ A ∈ P, A.length = 3)
    (u a b : V) (nd : [u,a,b].Nodup) (uc : u ∉ C.walk.support)
    (ac : a ∉ C.walk.support) (bc : b ∉ C.walk.support) (big : 5 ≤ C.length)
    (room : C.length + 4 ≤ Fintype.card V) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M)
    (full : (covered (H ::ₘ P) + M) + (route u [a,b] u + C.edges) = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = (C.length+3) ::ₘ H.length ::ₘ P.map SimpleGraph.Cycle.length := by
  classical
  obtain ⟨z,zc,az,bz⟩ := avoid_two_neighbors C H big a b
  have named : [u,z,a,b].Nodup := by
    simp [List.nodup_cons] at nd ⊢
    grind
  have absent (t) (ht : t = a ∨ t = b) : s(u,t) ∉ H.edges := by
    intro e
    have count := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup s(u,t)
    change (allEdges V).count s(u,t) ≤ 1 at count
    rw [← full,show covered (H ::ₘ P) = (H.edges : Multiset _) + covered P from cons_bind ..] at count
    simp only [count_add] at count
    have h₁ := Multiset.count_pos.mpr (show s(u,t) ∈ (H.edges : Multiset (Sym2 V)) from e)
    have h₂ : s(u,t) ∈ route u [a,b] u := by
      rcases ht with rfl|rfl
      · simp [route]
      · simp [route,Sym2.eq_swap]
    have := Multiset.count_pos.mpr h₂
    omega
  obtain ⟨N,hN,done|moved⟩ := move_triangle (H ::ₘ P) C u z a b z named zc (.inr ⟨rfl,uc⟩)
    ac bc M hm full
  · obtain ⟨Q,eq,lQ⟩ := done
    obtain ⟨D,hD,lD⟩ := restore_matching _ M N Q hN eq
    exact ⟨D,hD,by simpa using lD.trans lQ⟩
  obtain ⟨Q,rel,lQ,cover⟩ := moved
  obtain ⟨K,S,tr,_,rfl⟩ := Multiset.rel_cons_left.mp rel
  have kl := tr.1.1
  have sl : S.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length := by
    simpa only [map_cons,kl,cons_inj_right] using lQ
  have newTri (A) (hA : A ∈ S) : A.length = 3 := by
    have mem := Multiset.mem_map_of_mem SimpleGraph.Cycle.length hA
    rw [sl] at mem
    obtain ⟨D,hD,eq⟩ := Multiset.mem_map.mp mem
    exact eq.symm.trans (tri _ hD)
  have good : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm) (fun h => h ▸ matchingOrEmpty_map hm _)
  obtain ⟨t,ht,nt⟩ := matching_misses_one N good u a b (by simp [List.nodup_cons] at nd; tauto)
  have tc : t ∉ C.walk.support := by rcases ht with rfl|rfl <;> assumption
  have outside : Outside u z t := by simp [List.nodup_cons] at named; rcases ht with rfl|rfl <;> exact ⟨by grind,by grind⟩
  have noK : s(u,t) ∉ K.edges := by
    intro h
    rcases tr.2 _ h with h|h
    · exact absent t ht h
    · rw [Sym2.map_mk,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne outside.1 outside.2,
        Sym2.eq_swap (a := z)] at h
      rcases ht with rfl|rfl <;> contradiction
  obtain ⟨D,lD,eD,vert⟩ := make_triangle z a b (by simp [List.nodup_cons] at named ⊢; tauto)
  have un : u ∉ D.walk.support := by rw [vert]; simp [List.nodup_cons] at named; tauto
  have missD : s(u,t) ∉ D.edges := fun h => un (D.walk.fst_mem_support_of_mem_edges h)
  have missC : s(u,t) ∉ C.edges := fun h => uc (C.walk.fst_mem_support_of_mem_edges h)
  rw [← eD] at cover
  have memS : s(u,t) ∈ covered S := by
    have e : s(u,t) ∈ allEdges V := mem_edgeFinset.mpr outside.1.symm
    rw [← cover,show covered (K ::ₘ S) = (K.edges : Multiset _) + covered S from cons_bind ..] at e
    simpa only [mem_add,mem_coe,noK,false_or,nt,or_false,missD,missC] using e
  obtain ⟨B,hB,edgeB⟩ := mem_bind.mp memS
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hB
  have lB := newTri B (mem_cons_self ..)
  have onD : s(a,b) ∈ D.edges := by
    change s(a,b) ∈ (D.edges : Multiset (Sym2 V)); rw [eD]; simp [route]
  obtain ⟨F,eqF,lF⟩ := two_triangles_and_cycle (K ::ₘ R) D B C lD lB
    (triangle_one_attachment_of_edge D C lD a b onD ac bc)
    (triangle_one_attachment_of_edge B C lB u t edgeB uc tc) room
    (fun _ => ⟨t,(vert _).mpr (Or.inr ht),B.walk.snd_mem_support_of_mem_edges edgeB⟩)
    N good (by
      simp only [covered,cons_bind] at cover ⊢
      convert cover using 1
      ac_rfl)
  obtain ⟨W,hW,lW⟩ := restore_matching _ M N F hN eqF
  refine ⟨W,hW,?_⟩
  rw [lW,lF,← sl,map_cons,map_cons,lB,← kl]
  simp only [← singleton_add]
  ac_rfl

end BHP
end

/- BoundaryAddThree -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem boundary_add_three {V : Type*} [Fintype V] [DecidableEq V] (S : Family V)
    (A C H : SimpleGraph.Cycle (completeGraph V)) (lA : A.length = 3) (tri : ∀ T ∈ S, T.length = 3)
    (one : ∀ x ∈ A.walk.support, x ∈ C.walk.support → ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y)
    (big : 5 ≤ C.length) (boundary : C.length + 4 = Fintype.card V) (M : Multiset (Sym2 V))
    (hm : MatchingOrEmpty M) (full : covered (A ::ₘ C ::ₘ H ::ₘ S) + M = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = (C.length+3) ::ₘ H.length ::ₘ S.map SimpleGraph.Cycle.length := by
  classical
  have start (u a b : V) (eA : (A.edges : Multiset (Sym2 V)) = route u [a,b] u) :
      (covered (H ::ₘ S) + M) + (route u [a,b] u + C.edges) = allEdges V := by
    simp only [covered,cons_bind] at full ⊢
    rw [eA] at full
    convert full using 1
    ac_rfl
  by_cases meet : ∃ w, w ∈ A.walk.support ∧ w ∈ C.walk.support
  · obtain ⟨w,wa,wc⟩ := meet
    obtain ⟨a,b,nd,eA,mem⟩ := triangle_word_at A w wa lA
    have extra : A.walk.support.toFinset.card < C.walk.support.toFinsetᶜ.card := by
      rw [Finset.card_compl,TriangleOutside.support_size,TriangleOutside.support_size,lA]
      omega
    obtain ⟨v,vc,va⟩ := Finset.exists_mem_notMem_of_card_lt_card extra
    have vA : v ∉ A.walk.support := by simpa using va
    have vC : v ∉ C.walk.support := by simpa using vc
    have va' := mt (mem v).mp vA
    have named : [w,v,a,b].Nodup := by simp [List.nodup_cons] at nd va' ⊢; grind
    have ac : a ∉ C.walk.support := fun h => (List.nodup_cons.mp nd).1
      ((one a ((mem a).mp (by simp)) h w wa wc) ▸ (by simp : a ∈ [a,b]))
    have bc : b ∉ C.walk.support := fun h => (List.nodup_cons.mp nd).1
      ((one b ((mem b).mp (by simp)) h w wa wc) ▸ (by simp : b ∈ [a,b]))
    obtain ⟨N,hN,out⟩ := move_triangle (H ::ₘ S) C w v a b w named wc (.inl ⟨rfl,vC⟩)
      ac bc M hm (start w a b eA)
    rcases out with ⟨F,eF,lF⟩|⟨F,rel,lF,eF⟩
    · obtain ⟨Q,eq,lQ⟩ := restore_matching _ M N F hN eF
      exact ⟨Q,eq,by simpa using lQ.trans lF⟩
    · obtain ⟨K,R,tr,_,rfl⟩ := rel_cons_left.mp rel
      have kl := tr.1.1
      have rl : R.map SimpleGraph.Cycle.length = S.map SimpleGraph.Cycle.length := by
        simpa only [map_cons,kl,cons_inj_right] using lF
      have rt (T) (ht : T ∈ R) : T.length = 3 := by
        have mem := Multiset.mem_map_of_mem SimpleGraph.Cycle.length ht
        rw [rl] at mem
        obtain ⟨D,hD,eq⟩ := Multiset.mem_map.mp mem
        exact eq.symm.trans (tri _ hD)
      have good : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm) (fun h => h ▸ matchingOrEmpty_map hm _)
      obtain ⟨J,eq,lJ⟩ := disjoint_triangle_add_three R C K rt v a b
        (by simp [List.nodup_cons] at named ⊢; tauto) vC ac bc big boundary.le N good eF
      obtain ⟨Q,hQ,lQ⟩ := restore_matching _ M N J hN eq
      exact ⟨Q,hQ,by rw [lQ,lJ,← kl,rl]⟩
  · obtain ⟨a,b,nd,ed,mem⟩ := triangle_word_at A A.base A.walk.start_mem_support lA
    have off (t) (ht : t ∈ [A.base,a,b]) : t ∉ C.walk.support := fun h => meet ⟨t,(mem t).mp ht,h⟩
    exact disjoint_triangle_add_three S C H tri A.base a b nd (off _ (by simp))
      (off _ (by simp)) (off _ (by simp)) big boundary.le M hm (start _ _ _ ed)

end BHP
end

/- AddThreePacking -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem add_three_packing {V : Type*} [Fintype V] [DecidableEq V] (P : Family V)
    (C H : SimpleGraph.Cycle (completeGraph V)) (t : ℕ)
    (allTri : P.map SimpleGraph.Cycle.length = replicate (t+1) 3)
    (ham : H.length = Fintype.card V) (big : 15 ≤ Fintype.card V) (room : C.length+4 ≤ Fintype.card V)
    (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M) (full : covered (C ::ₘ H ::ₘ P) + M = allEdges V) :
    ∃ Q : Family V, covered Q + M = allEdges V ∧
      Q.map SimpleGraph.Cycle.length = (C.length+3) ::ₘ H.length ::ₘ replicate t 3 := by
  have tri (A) (ha : A ∈ P) : A.length = 3 := by
    have mem := Multiset.mem_map_of_mem SimpleGraph.Cycle.length ha
    rw [allTri] at mem
    exact eq_of_mem_replicate mem
  by_cases boundary : C.length+4 = Fintype.card V
  · obtain ⟨A,S,rfl,one⟩ := TriangleOutside.select_boundary_triangle P C H M hm full tri ham boundary
    have lA := tri A (mem_cons_self ..)
    obtain ⟨Q,eQ,lQ⟩ := boundary_add_three S A C H lA (fun a h => tri a (mem_cons_of_mem h)) one
      (by omega) boundary M hm (by
        simp only [covered,cons_bind] at full ⊢
        convert full using 1
        ac_rfl)
    have hS : S.map SimpleGraph.Cycle.length = replicate t 3 := by
      simpa only [map_cons,lA,replicate_succ,cons_inj_right] using allTri
    exact ⟨Q,eQ,by rw [lQ,hS]⟩
  · obtain ⟨A,B,S,rfl,oneA,oneB⟩ := TriangleOutside.select_two_triangles P C H M hm full tri ham (by omega)
    have lA := tri A (mem_cons_self ..)
    have lB := tri B (mem_cons_of_mem (mem_cons_self ..))
    obtain ⟨Q,eQ,lQ⟩ := two_triangles_and_cycle (H ::ₘ S) A B C lA lB oneA oneB room
      (fun e => (boundary e).elim) M hm (by
        simp only [covered,cons_bind] at full ⊢
        convert full using 1
        ac_rfl)
    have hS : 3 ::ₘ S.map SimpleGraph.Cycle.length = replicate t 3 := by
      simpa only [map_cons,lA,lB,replicate_succ,cons_inj_right] using allTri
    refine ⟨Q,eQ,?_⟩
    rw [lQ,map_cons,← hS]
    simp only [← singleton_add]
    ac_rfl

end BHP
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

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

theorem coverage_add (C D : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e := by
  classical simp [coverage]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι → Cycle G) :
    Multiset (Cycle G) := Finset.univ.val.map f

open Classical in
theorem coverage_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card := by
  simp [coverage, indexedFamily, Multiset.filter_map, Finset.card]

theorem lengths_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) {k : ℕ}
    (h : ∀ i, (f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k := by
  classical
  simp [lengths, indexedFamily, Multiset.map_map, h]

open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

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

end BHP
end

/- MatchingEdgeModel -/
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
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

end BHP
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

def AlspachHolds (n : ℕ) : Prop :=
  ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = edgeBudget n → Realizes n a

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

def middleSum (n : ℕ) (a : Multiset ℕ) :=
  (a.filter (fun x => 6 ≤ x ∧ x < n)).sum

theorem sum_by_length {n : ℕ} (hn : 6 ≤ n) (a : Multiset ℕ)
    (hb : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a.sum = 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + middleSum n a + n*a.count n := by
  induction a using Multiset.induction_on with
  | empty => simp [middleSum]
  | cons x a ih =>
    have h := hb x (by simp)
    have hsum := ih (fun y hy => hb y (by simp [hy]))
    simp only [Multiset.sum_cons, middleSum, Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one,
      Nat.add_zero] <;> omega

theorem middleSum_le {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    {d : ℕ} (hd : ∀ x ∈ a, 6 ≤ x → x < n → x ≤ d) : middleSum n a ≤ d := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hm : x ∈ s := by simp [hx]
    obtain ⟨hm, hl, hu⟩ := Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu

end BHP
end

/- PackingTransfer -/
section
namespace BHP
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem realizes_of_packing_transfer {n : ℕ} {L R : Multiset ℕ} (old : Realizes n L)
    (trade : ∀ (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
      covered P + M = allEdges (Fin n) → lengths P = L →
      ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧ lengths Q = R) : Realizes n R := by
  classical
  have solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Multiset (Sym2 (Fin n)))
      (model : G.edgeFinset.val + M = allEdges (Fin n)) (hm : MatchingOrEmpty M)
      (D : Multiset (SimpleGraph.Cycle G)) (hd : IsCycleDecomposition G D) (lD : lengths D = L) :
      ∃ F : Multiset (SimpleGraph.Cycle G), IsCycleDecomposition G F ∧ lengths F = R := by
    obtain ⟨P,hP,full⟩ := packing_from_decomposition M model hd
    obtain ⟨Q,eQ,lQ⟩ := trade P M hm full (hP.trans lD)
    obtain ⟨F,hF,lF⟩ := realize_packing (H := G) Q (by
      intro e
      have cov := add_right_cancel (eQ.trans model.symm)
      rw [← count_covered_eq_coverage,cov]
      by_cases he : e ∈ G.edgeSet
      · rw [if_pos he]
        exact nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ (mem_edgeFinset.mpr he)
      · rw [if_neg he,count_eq_zero]
        exact fun h => he (mem_edgeFinset.mp h))
    exact ⟨F,hF,lF.trans lQ⟩
  constructor
  · intro odd
    obtain ⟨D,hd,len⟩ := old.1 odd
    exact solve _ 0 (by simp [allEdges]) (Or.inl rfl) D hd len
  · intro even I hi
    obtain ⟨D,hd,len⟩ := old.2 even I hi
    let G := completeGraph (Fin n) \ I.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val :=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    apply solve G _ _ (perfect_matching_edges I hi) D hd len
    exact (congrArg (· + _) (same _ _)).trans (matching_complement_edges I)

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

theorem extract_cycle {C : Multiset (Cycle G)} {a : Multiset ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Multiset (Cycle G)), C = c ::ₘ D ∧ c.length = k ∧ lengths D = a := by
  have hm : k ∈ lengths C := by simp [hl]
  obtain ⟨c,hc,hk⟩ := Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a := ({k} : Multiset ℕ)) ?_⟩
  simpa only [lengths, Multiset.map_cons, hk, Multiset.singleton_add, add_comm a] using hl

open Classical in
theorem coverage_after_removal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : Cycle G} {D : Multiset (Cycle G)} (hc : IsCycleDecomposition G (c ::ₘ D))
    {e : Sym2 V} (he : e ∈ G.edgeSet) : coverage D e = if e ∈ c.edges then 0 else 1 := by
  classical
  have h := (decomposition_iff_coverage _).mp hc e (mem_edgeFinset.mpr he)
  by_cases hmem : e ∈ c.edges <;> simp only [coverage, Multiset.filter_cons, hmem, if_true, if_false, Multiset.card_add,
    Multiset.card_singleton, Multiset.card_zero] at h ⊢ <;> omega

def cyclicVertex (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i := c.walk.getVert i
  inj' := by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m := hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega

private theorem cyclic_succ (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    cyclicVertex c hm (i + 1) = c.walk.getVert (i.val+1) := by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m := hm
  have h3 := c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add, hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m := by omega
    rw [hi, Nat.mod_self, ← hl, Walk.getVert_zero, Walk.getVert_length]

theorem cyclic_edges (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m, s(cyclicVertex c hm i, cyclicVertex c hm (i+1)) = e := by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m := hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [cyclic_succ]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [cyclic_succ] at hi⟩

theorem hamilton_orientation [Fintype V] (c : Cycle G) (hm : c.length = Fintype.card V) :
    ∃ σ : Equiv.Perm V, (∀ u, σ (σ u) ≠ u) ∧
      ∀ e, e ∈ c.edges ↔ ∃ u, s(u,σ u) = e := by
  classical
  let m := Fintype.card V
  have h3 : 3 ≤ m := by change 3 ≤ Fintype.card V; rw [← hm]; exact c.isCycle.three_le_length
  let : NeZero m := ⟨by omega⟩
  let f := cyclicVertex c (m := m) hm
  let q : Fin m ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,Fintype.card_fin m⟩)
  let σ := (q.symm.trans (finRotate m)).trans q
  have hs (i : Fin m) : σ (q i) = q (i+1) := by simp [σ,finRotate_apply]
  refine ⟨σ,?_,?_⟩
  · intro u
    obtain ⟨i,rfl⟩ := q.surjective u
    rw [hs,hs]
    intro he
    have hn : (1+1 : Fin m) = 0 := by
      have := q.injective he
      rwa [add_assoc, add_eq_left] at this
    have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
    have ht := congrArg Fin.val hn
    rw [Fin.val_add,hone,Nat.mod_eq_of_lt (show 1+1 < m by omega)] at ht
    exact (by decide : (2 : ℕ) ≠ 0) ht
  · intro e
    rw [cyclic_edges c hm]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨q i,by rwa [hs]⟩
    · rintro ⟨u,hu⟩
      obtain ⟨i,rfl⟩ := q.surjective u
      exact ⟨i,by rwa [hs] at hu⟩

end BHP
end

/- JoinPatch -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem extend_labels {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (f : A ↪ V)
    (h : Fintype.card A + Fintype.card B = Fintype.card V) :
    ∃ q : A ⊕ B ≃ V, ∀ a, q (.inl a) = f a := by
  classical
  let r := Equiv.ofInjective f f.injective
  let s := Equiv.Set.sumCompl (Set.range f)
  have hc := Fintype.card_congr s
  have hr := Fintype.card_congr r
  rw [Fintype.card_sum] at hc
  let t : B ≃ ((Set.range f)ᶜ : Set V) := Fintype.equivOfCardEq (by omega)
  exact ⟨(r.sumCongr t).trans s,fun _ => rfl⟩

theorem image_edge_iff {A V : Type*} {G : SimpleGraph A} {H : SimpleGraph V}
    (f : G →g H) (x y : V) :
    (∃ e ∈ G.edgeSet, e.map f = s(x,y)) ↔ ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v := by
  constructor
  · rintro ⟨e,he,hf⟩
    induction e using Sym2.ind with
    | h u v =>
      change s(f u,f v) = s(x,y) at hf
      rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v,rfl,rfl,he⟩
      · exact ⟨v,u,rfl,rfl,G.adj_symm he⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨s(u,v),h,rfl⟩

def withoutCycle {V : Type*} {G : SimpleGraph V} (c : Cycle G) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y) ∉ c.edges
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1,Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

open Classical in
theorem remove_cycle_decomposition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Cycle G} {D : Multiset (Cycle G)}
    (hc : IsCycleDecomposition G (c ::ₘ D)) :
    ∃ E : Multiset (Cycle (withoutCycle c)), IsCycleDecomposition _ E ∧ lengths E = lengths D := by
  classical
  apply realize_packing D
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_edgeSet]
    have had : (withoutCycle c).Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ c.edges := Iff.rfl
    simp only [had]
    by_cases ha : G.Adj x y
    · have h := coverage_after_removal hc (show s(x,y) ∈ G.edgeSet from ha)
      by_cases hcy : s(x,y) ∈ c.edges <;> simp_all
    · have hz : coverage D s(x,y) = 0 := by
        by_contra! h
        exact ha (edge_of_positive_coverage (C := D) (e := s(x,y)) (by omega))
      simp [hz,ha]

end BHP
end

/- AlternatingPairs -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def pairIndex (k : ℕ) : Fin k × Bool ≃ Fin (2*k) where
  toFun p := ⟨2*p.1.val+p.2.toNat,by rcases p with ⟨i,b⟩; cases b <;> simp; omega⟩
  invFun x := (⟨x.val/2,by omega⟩, decide (x.val%2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> simp; omega
    · cases b <;> simp
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val%2 = 1 <;> simp [h] <;> omega

def pairEdge {ι V : Type*} (f : ι × Bool → V) (i : ι) : Sym2 V := s(f (i,false), f (i,true))

private theorem pair_succ {k : ℕ} [NeZero (2*k)] (i : Fin k) :
    pairIndex k (i,false) + 1 = pairIndex k (i,true) := by
  apply Fin.ext
  have hpos := i.isLt
  have ho : (1 : Fin (2*k)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*k by omega)
  rw [Fin.val_add,ho]
  change (2*i.val+0+1) % (2*k) = 2*i.val+1
  rw [Nat.mod_eq_of_lt (by omega)]

theorem alternating_pairs {V : Type*} {G : SimpleGraph V} (c : Cycle G) {k : ℕ}
    (hl : c.length = 2*k) :
    ∃ f g : Fin k × Bool ↪ V, Set.range f = Set.range g ∧
      (∀ e, e ∈ c.edges ↔ (∃ i, pairEdge f i = e) ∨ (∃ i, pairEdge g i = e)) ∧
      (∀ i j, pairEdge f i ≠ pairEdge g j) := by
  classical
  have hlen : c.walk.length = 2*k := hl
  have hc := c.isCycle.three_le_length
  let : NeZero (2*k) := ⟨by omega⟩
  let v := cyclicVertex c hl
  let a := pairIndex k
  let b := a.trans (finRotate (2*k))
  let f := a.toEmbedding.trans v
  let g := b.toEmbedding.trans v
  have h0 (i : Fin k) : a (i,false)+1 = a (i,true) := pair_succ i
  have hg (i : Fin k) (z : Bool) : g (i,z) = v (a (i,z)+1) := by
    change v ((finRotate (2*k)) _) = _
    rw [finRotate_apply]
  refine ⟨f,g,?_,?_,?_⟩
  · change Set.range (v ∘ a) = Set.range (v ∘ b)
    rw [Set.range_comp,Set.range_comp,a.surjective.range_eq,b.surjective.range_eq]
  · intro e
    rw [cyclic_edges c hl]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨⟨j,z⟩,rfl⟩ := a.surjective i
      cases z
      · exact Or.inl ⟨j,by rw [h0] at hi; exact hi⟩
      · apply Or.inr
        refine ⟨j,?_⟩
        rwa [pairEdge,hg,hg,h0]
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨a (i,false),by rw [h0]; rfl⟩
      · exact ⟨a (i,true),by rw [pairEdge,hg,hg,h0]⟩
  · intro i j h
    rw [pairEdge,pairEdge,hg,hg,h0,Sym2.eq_iff] at h
    change (v (a (i,false)) = v (a (j,true)) ∧ _) ∨
      (v (a (i,false)) = v (a (j,true)+1) ∧ v (a (i,true)) = v (a (j,true))) at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · have hz := a.injective (v.injective h)
      exact Bool.false_ne_true (congrArg Prod.snd hz)
    · obtain rfl : i = j := congrArg Prod.fst (a.injective (v.injective h'))
      have hz := v.injective h
      rw [← h0] at hz
      have he : (1+1 : Fin (2*k)) = 0 := by
        rw [add_assoc,eq_comm,add_eq_left] at hz
        exact hz
      have ho : (1 : Fin (2*k)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*k by omega)
      have ht := congrArg Fin.val he
      rw [Fin.val_add,ho,Nat.mod_eq_of_lt (show 1+1 < 2*k by omega)] at ht
      exact (by decide : (2 : ℕ) ≠ 0) ht

end BHP
end

/- MatchingFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def matchingCone (ι : Type*) : SimpleGraph (Option (ι × Bool)) where
  Adj u v := match u,v with
    | none,none => False
    | some p,some q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _,_ => True
  symm := ⟨by rintro (_|p) (_|q) h <;> first | trivial | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (_|p) h; exact h; exact h.2 rfl⟩

private def triangleAt {ι : Type*} (i : ι) : Cycle (matchingCone ι) where
  base := none
  walk := Walk.cons (G := matchingCone ι) (v := some (i,false)) trivial
    (Walk.cons (G := matchingCone ι) (v := some (i,true)) ⟨rfl,Bool.false_ne_true⟩
      (Walk.cons (G := matchingCone ι) (v := none) trivial Walk.nil))
  isCycle := by
    rw [Walk.isCycle_def,Walk.isTrail_def]
    refine ⟨?_,(fun h => by cases h),?_⟩
    · change ([s(none,some (i,false)),s(some (i,false),some (i,true)),
        s(some (i,true),none)] : List (Sym2 (Option (ι × Bool)))).Nodup
      simp
    · change [some (i,false),some (i,true),none].Nodup
      simp

private theorem triangleAt_edges {ι : Type*} (i : ι) : (triangleAt i).edges =
    [s(none,some (i,false)),s(some (i,false),some (i,true)),s(some (i,true),none)] := rfl

open Classical in
private theorem matchingCone_decompose (ι : Type*) [Fintype ι] :
    IsCycleDecomposition (matchingCone ι) (indexedFamily triangleAt) := by
  classical
  apply (decomposition_iff_coverage _).mpr
  intro e
  induction e using Sym2.ind with
  | h p q =>
    intro he
    have hh : (matchingCone ι).Adj p q := mem_edgeFinset.mp he
    rw [coverage_indexed]
    cases p with
    | none =>
      cases q with
      | none => exact hh.elim
      | some q =>
        obtain ⟨j,b⟩ := q
        cases b <;> simp [triangleAt_edges,Finset.filter_eq]
    | some p =>
      obtain ⟨i,b⟩ := p
      cases q with
      | none => cases b <;> simp [triangleAt_edges,Finset.filter_eq]
      | some q =>
        obtain ⟨j,c⟩ := q
        change i = j ∧ b ≠ c at hh
        obtain ⟨rfl,hbc⟩ := hh
        cases b <;> cases c <;> simp_all [triangleAt_edges,Finset.filter_eq]

def fanRegion {ι V : Type*} (f : ι × Bool → V) : Option V → Option V → Prop
  | none, none => False
  | none, some x | some x, none => x ∈ Set.range f
  | some x,some y => ∃ i, pairEdge f i = s(x,y)

open Classical in
theorem matching_fan {ι V : Type*} [Fintype ι] (f : ι × Bool ↪ V) :
    ∃ T : Multiset (Cycle (completeGraph (Option V))),
      lengths T = Multiset.replicate (Fintype.card ι) 3 ∧
        ∀ x y, coverage T s(x,y) = if fanRegion f x y then 1 else 0 := by
  classical
  let g : matchingCone ι →g completeGraph (Option V) :=
    ⟨Option.map f, fun h => (Option.map_injective f.injective).ne h.ne⟩
  have hg : Function.Injective g := Option.map_injective f.injective
  refine ⟨(indexedFamily triangleAt).map (liftCycle g hg), ?_, ?_⟩
  · exact (lengths_lift ..).trans (lengths_indexed _ (fun _ => rfl))
  · intro x y
    rw [coverage_lift g hg (matchingCone_decompose ι)]
    simp only [image_edge_iff]
    congr 1
    apply propext
    change (∃ u v : Option (ι × Bool), u.map f = x ∧ v.map f = y ∧ (matchingCone ι).Adj u v) ↔ _
    cases x with
    | none =>
      cases y with
      | none => simp [matchingCone,fanRegion]
      | some y => simp [Option.exists,matchingCone,fanRegion,Set.mem_range]
    | some x =>
      cases y with
      | none => simp [Option.exists,matchingCone,fanRegion,Set.mem_range]
      | some y =>
        simp only [Option.exists,Option.map,reduceCtorEq,false_and,and_false,exists_false,
          false_or,Option.some.injEq,fanRegion]
        constructor
        · rintro ⟨⟨i,b⟩,⟨j,c⟩,rfl,rfl,h⟩
          change i = j ∧ b ≠ c at h
          obtain ⟨rfl,h⟩ := h
          cases b <;> cases c <;> first | contradiction | exact ⟨_,rfl⟩ | exact ⟨_,Sym2.eq_swap⟩
        · rintro ⟨i,h⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Bool.false_ne_true⟩⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Ne.symm Bool.false_ne_true⟩⟩

end BHP
end

/- IndexedMatchingFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def triVertex {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Fin 3 → Option U :=
  ![none,some (f (i,false)),some (f (i,true))]

private theorem tri_inj {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Function.Injective (triVertex f i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [triVertex,f.injective.eq_iff]

def fanTriangle {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Cycle (completeGraph (Option U)) :=
  liftCycle ⟨triVertex f i,fun h => (tri_inj f i).ne h⟩ (tri_inj f i) triangle

theorem fanTriangle_edges {ι U : Type*} (f : ι × Bool ↪ U) (i) :
    (fanTriangle f i).edges = [s(none,some (f (i,false))),s(some (f (i,false)),some (f (i,true))),
      s(some (f (i,true)),none)] := rfl

private theorem fan_index_unique {ι U : Type*} (f : ι × Bool ↪ U) {i j} {e}
    (hi : e ∈ (fanTriangle f i).edges) (hj : e ∈ (fanTriangle f j).edges) : i = j := by
  simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> simp_all [f.injective.eq_iff]

private theorem fan_union {ι U : Type*} (f : ι × Bool ↪ U) (p q : Option U) :
    (∃ i, s(p,q) ∈ (fanTriangle f i).edges) ↔ fanRegion f p q := by
  cases p with
  | none =>
    cases q with
    | none => simp [fanRegion,fanTriangle_edges]
    | some q =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
  | some p =>
    cases q with
    | none =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
    | some q =>
      simp only [fanTriangle_edges,List.mem_cons,List.not_mem_nil,or_false,fanRegion,pairEdge]
      apply exists_congr
      intro i
      simp
      tauto

theorem indexed_matching_fan {ι U : Type*} [Fintype ι] (f : ι × Bool ↪ U) (u v : Option U) :
    coverage (indexedFamily (fanTriangle f)) s(u,v) =
      (open Classical in if fanRegion f u v then 1 else 0) := by
  classical
  rw [coverage_indexed]
  by_cases h : fanRegion f u v
  · obtain ⟨i,hi⟩ := (fan_union f u v).mpr h
    have eq (j) : s(u,v) ∈ (fanTriangle f j).edges ↔ j = i :=
      ⟨fun hj => fan_index_unique f hj hi,fun hj => hj ▸ hi⟩
    rw [if_pos h]
    apply Finset.card_eq_one.mpr
    exact ⟨i,Finset.ext (fun j => by simp [eq])⟩
  · have hn (i) : s(u,v) ∉ (fanTriangle f i).edges := fun hi => h ((fan_union f u v).mp ⟨i,hi⟩)
    simp [h,hn]

end BHP
end

/- LeftPacking -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V A : Type*} {G : SimpleGraph V}

def leftHom (G : SimpleGraph V) (A : Type*) : G →g completeGraph (V ⊕ A) :=
  ⟨Sum.inl,fun h => Sum.inl_injective.ne h.ne⟩

def leftFamily (A : Type*) (D : Multiset (Cycle G)) : Multiset (Cycle (completeGraph (V ⊕ A))) :=
  D.map (liftCycle (leftHom G A) Sum.inl_injective)

noncomputable def leftCount (D : Multiset (Cycle G)) : V ⊕ A → V ⊕ A → ℕ
  | .inl u,.inl v => coverage D s(u,v)
  | _,_ => 0

theorem left_coverage (D : Multiset (Cycle G)) (x y : V ⊕ A) :
    coverage (leftFamily A D) s(x,y) = leftCount D x y := by
  classical
  have mem (c : Cycle G) : s(x,y) ∈ (liftCycle (leftHom G A) Sum.inl_injective c).edges ↔
      ∃ u v : V, Sum.inl u = x ∧ Sum.inl v = y ∧ s(u,v) ∈ c.edges := by
    change _ ∈ (c.walk.map _).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    constructor
    · rintro ⟨d,hd,he⟩
      induction d using Sym2.ind with
      | h p q =>
        change s(Sum.inl p,Sum.inl q) = s(x,y) at he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨_,_,rfl,rfl,hd⟩
        · exact ⟨_,_,rfl,rfl,Sym2.eq_swap ▸ hd⟩
    · rintro ⟨p,q,rfl,rfl,hd⟩
      exact ⟨s(p,q),hd,rfl⟩
  induction D using Multiset.induction_on with
  | empty => cases x <;> cases y <;> simp [leftFamily,leftCount,coverage]
  | cons c D ih =>
    rw [leftFamily,Multiset.map_cons,coverage_cons]
    change _ + coverage (leftFamily A D) _ = _
    rw [ih]
    have elim (u v : V) : (∃ p q, p = u ∧ q = v ∧ s(p,q) ∈ c.edges) ↔ s(u,v) ∈ c.edges := by
      constructor
      · rintro ⟨_,_,rfl,rfl,h⟩
        exact h
      · exact fun h => ⟨u,v,rfl,rfl,h⟩
    cases x <;> cases y <;>
      simp only [leftCount,coverage_cons,mem,Sum.inl.injEq,reduceCtorEq,false_and,
        and_false,exists_false,elim,if_false,Nat.zero_add]

open Classical in
theorem decomposition_coverage [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C) (e : Sym2 V) :
    coverage C e = if e ∈ G.edgeSet then 1 else 0 := by
  classical
  split_ifs with h
  · exact (decomposition_iff_coverage _).mp hc e (mem_edgeFinset.mpr h)
  · by_contra! hh
    exact h (edge_of_positive_coverage (C := C) (e := e) (by omega))

end BHP
end

/- PlacedFan -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem mapped_coverage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) (P : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (P.map (liftCycle g hg)) (e.map g) = coverage P e := by
  classical
  unfold coverage
  rw [Multiset.filter_map,Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro c _
  simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hg]

theorem outside_coverage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) (P : Multiset (Cycle G)) {e : Sym2 W}
    (hn : ∀ a : Sym2 V, a.map g ≠ e) : coverage (P.map (liftCycle g hg)) e = 0 := by
  classical
  unfold coverage
  rw [Multiset.filter_map,Multiset.card_map,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  intro c _ he
  change e ∈ (c.walk.map g).edges at he
  rw [Walk.edges_map,List.mem_map] at he
  obtain ⟨a,_,h⟩ := he
  exact hn a h

def apexHom {U A : Type*} (a : A) : completeGraph (Option U) →g completeGraph (U ⊕ A) where
  toFun := fun v => v.elim (.inr a) Sum.inl
  map_rel' := by
    rintro (_|u) (_|v) h <;> simp_all

theorem apex_inj {U A : Type*} (a : A) : Function.Injective (apexHom (U := U) a) := by
  rintro (_|u) (_|v) h <;> simp_all [apexHom]

noncomputable def placedFan {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) :=
  (indexedFamily (fanTriangle f)).map (liftCycle (apexHom a) (apex_inj a))

theorem placed_lengths {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) :
    lengths (placedFan f a) = Multiset.replicate (Fintype.card ι) 3 :=
  (lengths_lift ..).trans (lengths_indexed _ (fun _ => rfl))

open Classical in
theorem placed_old {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a : A) (x y : U) :
    coverage (placedFan f a) s(.inl x,.inl y) = if ∃ i, pairEdge f i = s(x,y) then 1 else 0 := by
  classical
  have h := (mapped_coverage (apexHom a) (apex_inj a) _ s(some x,some y)).trans (indexed_matching_fan f _ _)
  change coverage _ ((s(some x,some y)).map (apexHom a)) = _
  by_cases hp : ∃ i, pairEdge f i = s(x,y) <;> simpa only [placedFan,fanRegion,hp,if_true,if_false] using h

open Classical in
theorem placed_cross {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a b : A) (x : U) :
    coverage (placedFan f a) s(.inl x,.inr b) = if a = b ∧ x ∈ Set.range f then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst b
    have ht := (mapped_coverage (apexHom a) (apex_inj a) _ s(some x,none)).trans (indexed_matching_fan f _ _)
    change coverage _ ((s(some x,none)).map (apexHom a)) = _
    by_cases hp : x ∈ Set.range f <;> simpa only [placedFan,fanRegion,hp,if_true,if_false,eq_self,true_and] using ht
  · rw [if_neg (fun hh => h hh.1)]
    apply outside_coverage
    intro e
    induction e using Sym2.ind with
    | h u v => cases u <;> cases v <;> simp [apexHom,h]

theorem placed_new {ι U A : Type*} [Fintype ι] (f : ι × Bool ↪ U) (a b c : A) :
    coverage (placedFan f a) s(.inr b,.inr c) = 0 := by
  classical
  by_cases h : a = b ∧ a = c
  · obtain ⟨rfl,rfl⟩ := h
    change coverage _ ((s((none : Option U),none)).map (apexHom a)) = _
    simpa [placedFan,fanRegion] using (mapped_coverage (apexHom a) (apex_inj a) _ s(none,none)).trans (indexed_matching_fan f _ _)
  · apply outside_coverage
    intro e
    induction e using Sym2.ind with
    | h u v =>
      cases u <;> cases v <;> simp_all [apexHom]
      grind

end BHP
end

/- Certificates -/
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def walkTo (base : V) : (u : V) → List V → Option (G.Walk u base)
  | u, [] => if h : G.Adj u base then some (.cons h .nil) else none
  | u, v :: vs => if h : G.Adj u v then (walkTo base v vs).map (.cons h) else none

def readCycle : List V → Option (Cycle G)
  | [] => none
  | u :: vs => do
    let w ← walkTo G u u vs
    if h : w.edges.Nodup ∧ 0 < w.length ∧ w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq => by simp [eq] at h,h.2.2⟩⟩
    else none

def family (rows : List (List V)) : Multiset (Cycle G) := ↑(rows.filterMap (readCycle G))

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

theorem decompose [Fintype V] {C : Multiset (Cycle G)} (hc : Covers G C) :
    IsCycleDecomposition G C := by
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => hc x y (mem_edgeFinset.mp he)

end BHP.Certificate
end

/- CycleTrade -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem pair_trade {V : Type*} {G : SimpleGraph V} (c d c' d' : Cycle G)
    (h : (c.edges : Multiset (Sym2 V)) + d.edges = (c'.edges : Multiset (Sym2 V)) + d'.edges)
    (R : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ d ::ₘ R) e = coverage (c' ::ₘ d' ::ₘ R) e := by
  classical
  have flag (z : Cycle G) :
      (if e ∈ z.edges then 1 else 0) = (z.edges : Multiset (Sym2 V)).count e := by
    rw [Multiset.coe_count]
    split_ifs with he
    · exact (List.count_eq_one_of_mem (l := z.edges) z.isCycle.edges_nodup he).symm
    · exact (List.count_eq_zero_of_not_mem he).symm
  have hc := congrArg (Multiset.count e) h
  simp only [Multiset.count_add] at hc
  simp only [coverage_cons,flag,← Nat.add_assoc,hc]

namespace CycleTrade

private def poly4 : Cycle (completeGraph (Fin 4)) :=
  (Certificate.readCycle (completeGraph (Fin 4)) [0,1,2,3]).get (by decide)

private def poly5 : Cycle (completeGraph (Fin 5)) :=
  (Certificate.readCycle (completeGraph (Fin 5)) [0,1,2,3,4]).get (by decide)

theorem square {V : Type*} (f : Fin 4 ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = 4 ∧
      c.edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 0)] := by
  let g : completeGraph (Fin 4) →g completeGraph V := ⟨f,fun h => f.injective.ne h⟩
  refine ⟨liftCycle g f.injective poly4,(Walk.length_map ..).trans rfl,?_⟩
  exact (Walk.edges_map ..).trans rfl

theorem pentagon {V : Type*} (f : Fin 5 ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = 5 ∧
      c.edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 4),s(f 4,f 0)] := by
  let g : completeGraph (Fin 5) →g completeGraph V := ⟨f,fun h => f.injective.ne h⟩
  refine ⟨liftCycle g f.injective poly5,(Walk.length_map ..).trans rfl,?_⟩
  exact (Walk.edges_map ..).trans rfl

end CycleTrade
end BHP
end

/- ThreeVertexTrade -/
section
namespace BHP.ThreeVertexTrade
open SimpleGraph AlspachConjecture

abbrev V (U : Type*) := U ⊕ Fin 3
private abbrev K (U : Type*) := completeGraph (V U)

private theorem detour {U : Type*} {G : SimpleGraph U} (c : Cycle G) :
    ∃ (y : U) (P : List (Sym2 U)) (H : Cycle (K U)), G.Adj c.base y ∧ c.edges = s(c.base,y) :: P ∧
      H.length = c.length+3 ∧ H.edges = s(.inl c.base,.inr 1) :: s(.inr 1,.inr 0) ::
        s(.inr 0,.inr 2) :: s(.inr 2,.inl y) :: P.map (Sym2.map Sum.inl) := by
  obtain ⟨x,p,hp⟩ := c
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g := leftHom G (Fin 3)
    let mid : (K U).Walk (.inr 1) (.inl x) :=
      .cons (v := .inr 0) (by simp [K]) (.cons (v := .inr 2) (by simp [K])
        (.cons (v := .inl y) (by simp [K]) (p.map g)))
    let loop : (K U).Walk (.inl x) (.inl x) := .cons (by simp [K]) mid
    have path : mid.IsPath := by
      apply Walk.IsPath.mk'
      change (Sum.inr 1 :: Sum.inr 0 :: Sum.inr 2 :: (p.map g).support).Nodup
      rw [Walk.support_map]
      have hpath := ((Walk.cons_isCycle_iff p h).mp hp).1.support_nodup.map
        (Sum.inl_injective (β := Fin 3))
      change (Sum.inr 1 :: Sum.inr 0 :: Sum.inr 2 :: List.map Sum.inl p.support : List (U ⊕ Fin 3)).Nodup
      simpa only [List.nodup_cons,List.mem_cons,List.mem_map,Sum.inr.injEq,reduceCtorEq,
        exists_false,and_false,not_false_eq_true,or_false,Fin.reduceEq,false_or,true_and] using hpath
    have hl : loop.length = (Walk.cons h p).length+3 := by
      change (p.map g).length+4 = p.length+4
      rw [Walk.length_map]
    have hcy : loop.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [loop] using path,by have := hp.three_le_length; omega⟩
    exact ⟨y,p.edges,⟨_,loop,hcy⟩,h,rfl,hl,by simp [Cycle.edges,loop,mid,g,leftHom]⟩

def extras {U : Type*} (x : U) : List (Sym2 (V U)) :=
  [s(.inl x,.inr 1),s(.inl x,.inr 2),s(.inr 0,.inr 1),s(.inr 0,.inr 2)]

theorem trade {k : ℕ} {U : Type*} [DecidableEq U] {G : SimpleGraph U} (f : Fin k × Bool ↪ U)
    (c : Cycle G) (hx : c.base ∉ Set.range f)
    (hy : ∀ y, G.Adj c.base y → y ∈ Set.range f) :
    ∃ J : Multiset (Cycle (K U)), lengths J = Multiset.replicate (k-1) 3 + {4} + {c.length+3} ∧
      ∀ e, coverage J e = coverage (leftFamily (Fin 3) ({c} : Multiset _) + placedFan f (2 : Fin 3)) e +
        (extras c.base).count e := by
  classical
  obtain ⟨y,P,H,hxy,hE,hl,hHE⟩ := detour c
  obtain ⟨⟨i,b⟩,hi⟩ := hy y hxy
  let z := f (i,!b)
  have hxz : c.base ≠ z := fun h => hx ⟨_,h.symm⟩
  have hyz : y ≠ z := by
    rw [← hi]
    exact f.injective.ne (by cases b <;> simp)
  let v : Fin 4 → V U := ![.inr 2,.inl c.base,.inl y,.inl z]
  have hvi : Function.Injective v := by
    clear * - v hxz hyz hxy
    have hne := hxy.ne
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [v]
  obtain ⟨Q,hQ,hQE⟩ := CycleTrade.square ⟨v,hvi⟩
  change Q.edges = [s(.inr 2,.inl c.base),s(.inl c.base,.inl y),s(.inl y,.inl z),s(.inl z,.inr 2)] at hQE
  let idx := (Finset.univ : Finset (Fin k)).val
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem (show i ∈ idx from Finset.mem_val.mpr (Finset.mem_univ i))
  let T := (R.map (fanTriangle f)).map (liftCycle (apexHom (2 : Fin 3)) (apex_inj _))
  let A := liftCycle (apexHom (2 : Fin 3)) (apex_inj _) (fanTriangle f i)
  have hs : placedFan f (2 : Fin 3) = A ::ₘ T := by
    change (idx.map (fanTriangle f)).map _ = _
    rw [hR,Multiset.map_cons,Multiset.map_cons]
  have hT : lengths T = Multiset.replicate (k-1) 3 := by
    have hc : R.card = k-1 := by
      have h' : idx.card = k := by simp [idx]
      rw [hR,Multiset.card_cons] at h'
      omega
    rw [← hc]
    apply (lengths_lift ..).trans
    change Multiset.map SimpleGraph.Cycle.length (R.map (fanTriangle f)) = _
    rw [Multiset.map_map,show (SimpleGraph.Cycle.length ∘ fanTriangle f) = fun _ => 3 from funext (fun _ => rfl)]
    exact Multiset.map_const' .. 
  have hAE : A.edges = [s(.inr 2,.inl (f (i,false))),s(.inl (f (i,false)),.inl (f (i,true))),
      s(.inl (f (i,true)),.inr 2)] := rfl
  let L := liftCycle (leftHom G (Fin 3)) Sum.inl_injective c
  have hLE : L.edges = s(.inl c.base,.inl y) :: P.map (Sym2.map Sum.inl) :=
    (Walk.edges_map ..).trans (congrArg (List.map (Sym2.map Sum.inl)) hE)
  have hbag : (H.edges : Multiset (Sym2 (V U))) + Q.edges = (L.edges : Multiset (Sym2 (V U))) +
      A.edges + ↑(extras c.base) := by
    rw [hHE,hQE,hLE,hAE,← hi]
    cases b <;> simp only [z,extras,Bool.not_false,Bool.not_true,← Multiset.cons_coe,← Multiset.singleton_add,
      Multiset.coe_nil,add_zero,Sym2.eq_swap] <;> abel
  refine ⟨H ::ₘ Q ::ₘ T,?_,fun e => ?_⟩
  · have consL (a : Cycle (K U)) (D) : lengths (a ::ₘ D) = a.length ::ₘ lengths D := Multiset.map_cons ..
    rw [consL,consL,hl,hQ,hT]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have hflag (a : Cycle (K U)) : (a.edges : Multiset (Sym2 (V U))).count e =
        if e ∈ a.edges then 1 else 0 := by
      rw [Multiset.coe_count]
      split_ifs with h
      · exact List.count_eq_one_of_mem a.isCycle.edges_nodup h
      · exact List.count_eq_zero_of_not_mem h
    have hh := congrArg (Multiset.count e) hbag
    simp only [Multiset.count_add,hflag,Multiset.coe_count] at hh
    have hsingleton : leftFamily (Fin 3) ({c} : Multiset _) = L ::ₘ 0 := rfl
    rw [hs,hsingleton,coverage_add]
    simp only [coverage_cons,show coverage (0 : Multiset (Cycle (K U))) e = 0 by simp [coverage]]
    split_ifs at hh ⊢ <;> omega

end BHP.ThreeVertexTrade
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

def pairMatching {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts := Set.univ
  Adj x y := (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2
  adj_sub := by intro x y h he; subst y; exact h.2 rfl
  edge_vert := by simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem pairMatching_perfect {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1, !(q x).2), ?_, ?_⟩
  · change (q x).1 = _ ∧ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- MatchPacking -/
section
namespace BHP
open SimpleGraph AlspachConjecture

private def across {ι V : Type*} (part : V → ι) : SimpleGraph V where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

open Classical in
theorem realize_matching_packing {n : ℕ} (he : Even n) {V ι : Type*} [Fintype V] [Fintype ι]
    (enc : V ≃ ι × Bool) (hi : Fintype.card ι = n/2) {a : Multiset ℕ}
    (C : Multiset (Cycle (completeGraph V))) (hlen : lengths C = a)
    (hc : ∀ x y, coverage C s(x,y) = if (enc x).1 ≠ (enc y).1 then 1 else 0) : Realizes n a := by
  classical
  let tag (x) := (enc x).1
  obtain ⟨B,hB,hL⟩ := realize_packing (H := across tag) C (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [mem_edgeSet,across,tag] using hc x y)
  refine ⟨fun ho => False.elim (Nat.not_odd_iff_even.mpr he ho),fun _ I hI => ?_⟩
  obtain ⟨r,hr⟩ := matching_coordinates I hI
  let s : ι ≃ Fin (n/2) := Fintype.equivOfCardEq (by simpa using hi)
  let z := enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
  refine transport_decomposition z ?_ hB (hL.trans hlen)
  intro u v
  change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v ∧ ¬ I.Adj (r (s (enc u).1,(enc u).2)) (r (s (enc v).1,(enc v).2))
  rw [hr,z.injective.ne_iff,s.injective.eq_iff]
  constructor
  · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
  · rintro ⟨h,hh⟩ eq
    exact hh ⟨eq,fun hv => h (enc.injective (Prod.ext eq hv))⟩

end BHP
end

/- Predecessors -/
section
namespace BHP

theorem predecessor_budgets {n : ℕ} (hn : 3 ≤ n) :
    (Odd n →
      edgeBudget n = edgeBudget (n-1) + 3*((n-1)/2) ∧
      edgeBudget n = edgeBudget (n-2) + (2*n-3)) ∧
    (Even n →
      edgeBudget n = edgeBudget (n-1) + (n-2)/2 ∧
      edgeBudget n = edgeBudget (n-2) + 2*(n-2)) := by
  have h1 := Nat.choose_succ_succ (n-1) 1
  have h2 := Nat.choose_succ_succ (n-2) 1
  rw [show (n-1).succ = n by omega] at h1
  rw [show (n-2).succ = n-1 by omega] at h2
  simp only [show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h1 h2
  have hl : (n-1) ≤ n.choose 2 := by omega
  have hx : (n-2) ≤ (n-1).choose 2 := by omega
  have h3 := Nat.choose_succ_succ (n-3) 1
  rw [show (n-3).succ = n-2 by omega] at h3
  simp only [show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h3
  constructor
  · intro ho
    obtain ⟨k, hk⟩ := ho
    simp only [edgeBudget, if_pos (show Odd n from ⟨k, hk⟩),
      if_neg (show ¬ Odd (n-1) by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-2) from ⟨k-1, by omega⟩)]
    omega
  · intro he
    obtain ⟨k,hk⟩ := he
    simp only [edgeBudget, if_neg (show ¬ Odd n by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-1) from ⟨k-1, by omega⟩),
      if_neg (show ¬ Odd (n-2) by rintro ⟨j,hj⟩; omega)]
    omega

theorem split_copies {a : Multiset ℕ} {c t : ℕ} (h : t ≤ a.count c) :
    ∃ b, a = b + Multiset.replicate t c := by
  exact ⟨_, (tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp h)).symm⟩

theorem prepare_predecessor {n p c t : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hcount : t ≤ a.count c) (hold : AlspachHolds p)
    (hu : ∀ x ∈ a, x ≤ p) (extra : Multiset ℕ)
    (hx : ∀ x ∈ extra, 3 ≤ x ∧ x ≤ p)
    (hs : edgeBudget n + extra.sum = edgeBudget p + t*c) :
    ∃ b, a = b + Multiset.replicate t c ∧ Realizes p (b + extra) := by
  obtain ⟨b, hb⟩ := split_copies hcount
  refine ⟨b, hb, hold _ ?_ ?_⟩
  · intro x h
    rcases Multiset.mem_add.mp h with h | h
    · have hm : x ∈ a := hb ▸ Multiset.mem_add.mpr (.inl h)
      exact ⟨(ha.bounds x hm).1, hu x hm⟩
    · exact hx x h
  · have h := ha.total
    rw [hb, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h
    rw [Multiset.sum_add]
    omega

theorem zero_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (∀ x ∈ a, x ≤ n-1) ∧
    (0 < a.count 4 → ∀ x ∈ a, x ≤ n-3) ∧
    (0 < a.count 5 → ∀ x ∈ a, x ≤ n-5) := by
  have h (x) (hx : x ∈ a) : x < n := by
    have := (ha.bounds x hx).2
    have := Multiset.count_pos.mpr hx
    by_contra! hn
    obtain rfl : x = n := by omega
    omega
  refine ⟨fun x hx => by have := h x hx; omega, ?_, ?_⟩
  · intro hc x hx
    have := ha.four_gap hc x
    have := h x hx
    have := Multiset.count_pos.mpr hx
    omega
  · intro hc x hx
    have := ha.five_gap hc x
    have := h x hx
    have := Multiset.count_pos.mpr hx
    omega

theorem odd_predecessor_3 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-1)/2) ≤ a.count 3) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-1)/2) 3 ∧ Realizes (n-1) (b) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    0 (by simp) (by simp only [Multiset.sum_zero, Nat.add_zero]; omega)
  simpa using h

theorem odd_predecessor_4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n+1)/2) ≤ a.count 4) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate ((n+1)/2) 4 ∧ Realizes (n-2) (b + ({5} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b4 (by omega) x hx; omega)
    ({5} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem odd_predecessor_5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-1)/2) ≤ a.count 5) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-1)/2) 5 ∧ Realizes (n-1) (b + ({n-1} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).1 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    ({n-1} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem even_predecessor_3 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-2)/2) ≤ a.count 3) (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + Multiset.replicate ((n-2)/2) 3 ∧ Realizes (n-1) (b + ({n-2} : Multiset ℕ)) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).1
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := bu x hx; omega)
    ({n-2} : Multiset ℕ) (by simp; omega) (by simp only [Multiset.sum_singleton]; omega)
  simpa using h

theorem even_predecessor_4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : ((n-2)/2) ≤ a.count 4) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate ((n-2)/2) 4 ∧ Realizes (n-2) (b) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b4 (by omega) x hx; omega)
    0 (by simp) (by simp only [Multiset.sum_zero, Nat.add_zero]; omega)
  simpa using h

theorem even_predecessor_5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (hp : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0)
    (ht : (n-2) ≤ a.count 5) (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + Multiset.replicate (n-2) 5 ∧ Realizes (n-2) (b + (Multiset.replicate 3 (n-2))) := by
  obtain ⟨bu, b4, b5⟩ := zero_bounds ha hh
  have hbudget := ((predecessor_budgets (n := n) (by omega)).2 hp).2
  obtain ⟨k, hk⟩ := hp
  have h := prepare_predecessor ha ht hold (fun x hx => by have := b5 (by omega) x hx; omega)
    (Multiset.replicate 3 (n-2)) (by intros x hx; have := Multiset.eq_of_mem_replicate hx; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
  simpa using h

end BHP
end

/- OnePredecessors -/
section
namespace BHP

private theorem prepare {n p : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 1) (hold : AlspachHolds p) (removed extra : Multiset ℕ)
    (hr : removed ≤ a) (hn : n ∈ removed)
    (hu : ∀ x ∈ a, x < n → x ≤ p) (hx : ∀ x ∈ extra, 3 ≤ x ∧ x ≤ p)
    (hs : edgeBudget n + extra.sum = edgeBudget p + removed.sum) :
    ∃ b, a = b + removed ∧ Realizes p (b + extra) := by
  let b := a - removed
  have hb : b + removed = a := tsub_add_cancel_of_le hr
  refine ⟨b,hb.symm,hold _ ?_ ?_⟩
  · intro x hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · have hm' : x ∈ a := hb ▸ Multiset.mem_add.mpr (.inl hm)
      have hbn : b.count n = 0 := by
        have hc := congrArg (Multiset.count n) hb
        rw [Multiset.count_add,hh] at hc
        have := Multiset.count_pos.mpr hn
        omega
      have hne : x ≠ n := fun eq => Multiset.count_eq_zero.mp hbn (eq ▸ hm)
      have h := ha.bounds x hm'
      exact ⟨h.1,hu x hm' (by omega)⟩
    · exact hx _ hm
  · have h := (congrArg Multiset.sum hb).trans ha.total
    rw [Multiset.sum_add] at h ⊢
    omega

private theorem gap {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) (h4 : 0 < a.count 4)
    (x : ℕ) (hm : x ∈ a) (hu : x < n) : x ≤ n-3 := by
  have := ha.four_gap h4 x
  have := Multiset.count_pos.mpr hm
  omega

private theorem enough {n c d t : ℕ} {a : Multiset ℕ} (hc : c ≠ n) (hd : d ≠ n)
    (hcd : c ≠ d) (ht : t ≤ a.count c) (hd' : 1 ≤ a.count d) (hn : 1 ≤ a.count n) :
    Multiset.replicate t c + {d} + {n} ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

private theorem enoughSquares {n t : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ht : t ≤ a.count 4) (hh : a.count n = 1) : Multiset.replicate t 4 + {n} ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

theorem prepare_odd3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3) (hd : 1 ≤ a.count 4)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-5)/2) 3 + {4} + {n}) ∧ Realizes (n-1) (b + ({n-2} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_odd3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3) (hd : 1 ≤ a.count 5)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-5)/2) 3 + {5} + {n}) ∧ Realizes (n-1) (b + ({n-1} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (3*n-14)/2 ≤ a.count 3) (hd : 1 ≤ a.count 4)
    (hold : AlspachHolds (n-3)) :
    ∃ b, a = b + (Multiset.replicate ((3*n-14)/2) 3 + {4} + {n}) ∧ Realizes (n-3) (b + ({n-4} + {n-4} + {n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (gap ha hd)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).2
    have hprev : Even (n-2) := by obtain ⟨k,hk⟩ := ho; exact ⟨k-1,by omega⟩
    have hdiff := ((predecessor_budgets (n := n-2) (by omega)).2 hprev).1
    rw [show n-2-1 = n-3 by omega] at hdiff
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-6)/2 ≤ a.count 3) (hd : 1 ≤ a.count 5)
    (hold : AlspachHolds (n-1)) :
    ∃ b, a = b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n}) ∧ Realizes (n-1) (b + ({n-2} + {n-1} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enough (by omega) (by omega) (by decide) ht hd (by omega)) (by simp) (fun _ _ h => by omega)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).1
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_odd4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-3)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + (Multiset.replicate ((n-3)/2) 4 + {n}) ∧ Realizes (n-2) (b + ({n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enoughSquares hn ht hh) (by simp) (fun x hx hu => by have := gap ha (by omega) x hx hu; omega)
  · intro x hx
    simp only [Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).1 ho).2
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

theorem prepare_even4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-2)/2 ≤ a.count 4)
    (hold : AlspachHolds (n-2)) :
    ∃ b, a = b + (Multiset.replicate ((n-2)/2) 4 + {n}) ∧ Realizes (n-2) (b + ({3} + {n-3} : Multiset ℕ)) := by
  apply prepare ha hh hold _ _ (enoughSquares hn ht hh) (by simp) (fun x hx hu => by have := gap ha (by omega) x hx hu; omega)
  · intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    omega
  · have hbudget := ((predecessor_budgets (n := n) (by omega)).2 ho).2
    obtain ⟨k,hk⟩ := ho
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
    omega

end BHP
end

/- InsertVertex -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem insert_vertex {U : Type*} {G : SimpleGraph U} (c : Cycle G) :
    ∃ (x y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (Option U))),
      x = c.base ∧ G.Adj x y ∧ s(x,y) ∉ P ∧ c.edges = s(x,y) :: P ∧
      H.length = c.length+1 ∧ H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some) := by
  obtain ⟨x,w,hw⟩ := c
  cases w with
  | nil => exact (hw.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (Option U) := ⟨some,fun h => Option.some_injective _ |>.ne h.ne⟩
    let rest := p.map g
    let middle : (completeGraph (Option U)).Walk none (some x) := .cons (v := some y) (by simp) rest
    let loop : (completeGraph (Option U)).Walk (some x) (some x) := .cons (by simp) middle
    have hp := (Walk.cons_isCycle_iff p h).mp hw
    have hpath : middle.IsPath := by
      apply Walk.IsPath.mk'
      change (none :: (p.map g).support).Nodup
      rw [Walk.support_map,List.nodup_cons]
      exact ⟨by simp [g],hp.1.support_nodup.map (Option.some_injective _)⟩
    have hlen : loop.length = (Walk.cons h p).length + 1 := by
      simp [loop,middle,rest]
    have hc : loop.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa [loop] using hpath,by have := hw.three_le_length; omega⟩
    exact ⟨x,y,p.edges,⟨_,loop,hc⟩,rfl,h,hp.2,rfl,hlen,by simp [Cycle.edges,loop,middle,rest,g]⟩

end BHP
end

/- NearHamilton -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem unique_missing {U : Type*} [Fintype U] {G : SimpleGraph U} (c : Cycle G)
    (h : c.length+1 = Fintype.card U) : ∃! w : U, w ∉ c.walk.support := by
  classical
  let s := c.walk.support.tail.toFinset
  have hs : s.card = c.length := by
    rw [List.toFinset_card_of_nodup c.isCycle.support_nodup,List.length_tail,c.walk.length_support]
    rfl
  have hc : sᶜ.card = 1 := by rw [Finset.card_compl,hs]; omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  have ch (u : U) : u ∉ c.walk.support ↔ u = w := by
    have cp : u ∈ sᶜ ↔ u = w := by simp [hw]
    rw [← cp,Finset.mem_compl]
    apply not_congr
    rw [c.walk.mem_support_iff]
    change (u = c.base ∨ u ∈ c.walk.support.tail) ↔ u ∈ c.walk.support.tail.toFinset
    simp only [List.mem_toFinset]
    exact ⟨fun h => h.elim (fun e => e ▸ c.walk.end_mem_tail_support c.isCycle.not_nil) id,Or.inr⟩
  exact ⟨w,(ch w).mpr rfl,fun u hu => (ch u).mp hu⟩

theorem insert_two_vertices {U : Type*} {G : SimpleGraph U} (c : Cycle G) (w : U)
    (hw : w ∉ c.walk.support) :
    ∃ (y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (Option U))),
      G.Adj c.base y ∧ s(c.base,y) ∉ P ∧ c.edges = s(c.base,y) :: P ∧
      H.length = c.length+2 ∧ H.edges = s(some c.base,some w) :: s(some w,none) ::
        s(none,some y) :: P.map (Sym2.map some) := by
  obtain ⟨x,p,hp⟩ := c
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (Option U) := ⟨some,fun h => (Option.some_injective _).ne h.ne⟩
    have hn : w ≠ x ∧ w ∉ p.support := by simpa using hw
    let mid : (completeGraph (Option U)).Walk (some w) (some x) :=
      .cons (v := none) (by simp) (.cons (v := some y) (by simp) (p.map g))
    let loop : (completeGraph (Option U)).Walk (some x) (some x) :=
      .cons (by exact (Option.some_injective _).ne hn.1.symm) mid
    have rest := (Walk.cons_isCycle_iff p h).mp hp
    have path : mid.IsPath := by
      apply Walk.IsPath.mk'
      change (some w :: none :: (p.map g).support).Nodup
      rw [Walk.support_map]
      simp [g,hn.2,rest.1.support_nodup.map (Option.some_injective _)]
    have hl : loop.length = (Walk.cons h p).length+2 := by simp [loop,mid]
    have hc : loop.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [loop] using path,by have := hp.three_le_length; omega⟩
    exact ⟨y,p.edges,⟨_,loop,hc⟩,h,rest.2,rfl,hl,by simp [Cycle.edges,loop,mid,g]⟩

end BHP
end

/- EvenThreeFour -/
section
namespace BHP.EvenThreeFour
open SimpleGraph AlspachConjecture ThreeVertexTrade

private def label {k U} (q : (Fin k × Bool) ⊕ Unit ≃ U) :
    U ⊕ Fin 3 ≃ (Fin k ⊕ Bool) × Bool where
  toFun
    | .inl u => match q.symm u with
      | .inl (i,b) => (.inl i,b)
      | .inr _ => (.inr false,false)
    | .inr i => ![(.inr false,true),(.inr true,false),(.inr true,true)] i
  invFun
    | (.inl i,b) => .inl (q (.inl (i,b)))
    | (.inr false,false) => .inl (q (.inr ()))
    | (.inr false,true) => .inr 0
    | (.inr true,false) => .inr 1
    | (.inr true,true) => .inr 2
  left_inv := by
    rintro (u|i)
    · obtain ⟨(⟨i,b⟩|⟨⟩),rfl⟩ := q.surjective u <;> simp
    · fin_cases i <;> rfl
  right_inv := by rintro ⟨(i|(_|_)),(_|_)⟩ <;> simp

private theorem labels {k U} {f : Fin k × Bool ↪ U} (q : (Fin k × Bool) ⊕ Unit ≃ U)
    (hq : ∀ p, q (.inl p) = f p) :
    (∀ x, x ∈ Set.range f ↔ x ≠ q (.inr ())) ∧
    (∀ x y, x ≠ y → ((∃ i, pairEdge f i = s(x,y)) ↔
      (label q (.inl x)).1 = (label q (.inl y)).1)) ∧
    (∀ x (i : Fin 3), (label q (.inl x)).1 = (label q (.inr i)).1 ↔
      x = q (.inr ()) ∧ i = 0) := by
  constructor
  · intro x
    obtain ⟨(p|⟨⟩),rfl⟩ := q.surjective x
    · exact iff_of_true ⟨p,(hq p).symm⟩ (q.injective.ne Sum.inl_ne_inr)
    · simp only [ne_self_iff_false,iff_false]
      rintro ⟨p,h⟩
      exact Sum.inl_ne_inr (q.injective ((hq p).trans h))
  constructor
  · intro x y hn
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective y <;>
      simp [label,pairEdge,← hq,q.injective.eq_iff] at hn ⊢ <;> grind
  · intro x i
    obtain ⟨(⟨j,b⟩|⟨⟩),rfl⟩ := q.surjective x <;> fin_cases i <;> simp [label,q.injective.eq_iff]

set_option maxHeartbeats 1600000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-3) (b+({n-4}+{n-4}+{n-3} : Multiset ℕ))) :
    Realizes n (b+(Multiset.replicate ((3*n-14)/2) 3 + {4} + {n})) := by
  classical
  obtain ⟨t,ht⟩ := he
  let U := Fin (n-3)
  let k := (n-4)/2
  obtain ⟨D,hD,hL⟩ := hb.1 ⟨t-2,by omega⟩
  have hh : lengths D = b+{n-4}+{n-4}+{n-3} := hL.trans (by ac_rfl)
  obtain ⟨H,D',rfl,hl,hD'⟩ := extract_cycle hh
  obtain ⟨c₁,D'',rfl,h₁,hD''⟩ := extract_cycle hD'
  obtain ⟨c₂,R,rfl,h₂,hR⟩ := extract_cycle hD''
  obtain ⟨f₁,g₁,hr₁,hc₁,hd₁⟩ := alternating_pairs c₁ (show c₁.length = 2*k by dsimp [k]; omega)
  obtain ⟨f₂,g₂,hr₂,hc₂,hd₂⟩ := alternating_pairs c₂ (show c₂.length = 2*k by dsimp [k]; omega)
  obtain ⟨q₁,hq₁⟩ := extend_labels (B := Unit) f₁ (by simp [k]; omega)
  obtain ⟨q₂,hq₂⟩ := extend_labels (B := Unit) f₂ (by simp [k]; omega)
  obtain ⟨r₁,pairs,newPair⟩ := labels q₁ hq₁
  have r₂ := (labels q₂ hq₂).1
  let x := q₂ (.inr ())
  have hsp : x ∈ H.walk.support := by
    let v := cyclicVertex H hl
    obtain ⟨i,h⟩ := (Finite.injective_iff_bijective.mp v.injective).surjective x
    exact h ▸ H.walk.getVert_mem_support i.val
  let d : Cycle (completeGraph U) := ⟨x,H.walk.rotate x hsp,H.isCycle.rotate hsp⟩
  have dE (e) : e ∈ d.edges ↔ e ∈ H.edges := (H.walk.rotate_edges x hsp).perm.mem_iff
  have dl : d.length = H.length := Walk.length_rotate ..
  have off : d.base ∉ Set.range g₂ := by rw [← hr₂,r₂]; exact not_not_intro rfl
  have on (y) (h : (completeGraph U).Adj d.base y) : y ∈ Set.range g₂ := by
    rw [← hr₂,r₂]
    exact h.symm
  obtain ⟨J,jL,jCov⟩ := ThreeVertexTrade.trade g₂ d off on
  let A := placedFan g₁ (0 : Fin 3)
  let B := placedFan f₂ (1 : Fin 3)
  let L := leftFamily (Fin 3) R
  let P := L + J + A + B
  let enc := label q₁
  refine realize_matching_packing (show Even n from ⟨t,ht⟩) enc (by simp [k]; omega) P ?_ ?_
  · have addL (a b : Multiset (Cycle (completeGraph (U ⊕ Fin 3)))) : lengths (a+b) = lengths a + lengths b :=
      Multiset.map_add ..
    have lR : lengths L = b := (lengths_lift ..).trans hR
    have la : lengths A = Multiset.replicate k 3 := by simpa [A] using placed_lengths g₁ (0 : Fin 3)
    have lb : lengths B = Multiset.replicate k 3 := by simpa [B] using placed_lengths f₂ (1 : Fin 3)
    rw [show P = L+J+A+B from rfl,addL,addL,addL,lR,jL,la,lb,dl,hl,
      show n-3+3 = n by omega,show (3*n-14)/2 = k-1+k+k by dsimp [k]; omega,
      Multiset.replicate_add,Multiset.replicate_add]
    ac_rfl
  · intro u v
    by_cases hUV : u = v
    · subst v
      have zero : coverage P s(u,u) = 0 := by
        by_contra! h
        exact (edge_of_positive_coverage (C := P) (by omega : 0 < coverage P s(u,u)) : s(u,u) ∈ (completeGraph (U ⊕ Fin 3)).edgeSet) rfl
      rw [zero,if_neg (not_not_intro rfl)]
    change coverage (L+J+A+B) s(u,v) = _
    rw [coverage_add,coverage_add,coverage_add,jCov,coverage_add]
    rcases u with u|i <;> rcases v with v|j
    · simp only [L,A,B,left_coverage,leftCount,placed_old]
      have ho := decomposition_coverage hD s(u,v)
      have edge : s(u,v) ∈ (completeGraph U).edgeSet := fun eq => hUV (congrArg Sum.inl eq)
      rw [if_pos edge] at ho
      simp only [coverage_cons,hc₁,hc₂] at ho
      have sing : coverage ({d} : Multiset _) s(u,v) = if s(u,v) ∈ H.edges then 1 else 0 := by
        change coverage (d ::ₘ 0) _ = _
        rw [coverage_cons,show coverage (0 : Multiset (Cycle (completeGraph U))) s(u,v) = 0 by simp [coverage],add_zero]
        have hmem := dE s(u,v)
        split_ifs <;> tauto
      rw [sing]
      have zero : (extras d.base).count s(Sum.inl u,Sum.inl v) = 0 := by simp [extras]
      rw [zero]
      have excl₁ : (∃ i, pairEdge f₁ i = s(u,v)) → ¬∃ j, pairEdge g₁ j = s(u,v) := by
        rintro ⟨i,hi⟩ ⟨j,hj⟩
        exact hd₁ _ _ (hi.trans hj.symm)
      have excl₂ : (∃ i, pairEdge f₂ i = s(u,v)) → ¬∃ j, pairEdge g₂ j = s(u,v) := by
        rintro ⟨i,hi⟩ ⟨j,hj⟩
        exact hd₂ _ _ (hi.trans hj.symm)
      have heq : u ≠ v := fun eq => hUV (congrArg Sum.inl eq)
      have matchEq := pairs u v heq
      dsimp only [enc]
      clear * - ho excl₁ excl₂ matchEq
      split_ifs at ho ⊢ <;> grind
    · simp only [L,A,B,left_coverage,leftCount,placed_cross,zero_add]
      have rA : u ∈ Set.range g₁ ↔ u ≠ q₁ (.inr ()) := hr₁ ▸ r₁ u
      have rB : u ∈ Set.range g₂ ↔ u ≠ x := hr₂ ▸ r₂ u
      have rr := newPair u j
      dsimp only [enc]
      fin_cases j <;> simp [extras,d,rA,rB,r₂,List.count_cons] at rr ⊢ <;> split_ifs <;> grind
    · have symmetry : s(Sum.inr i,Sum.inl v) = s(Sum.inl v,Sum.inr i) := Sym2.eq_swap
      rw [symmetry]
      simp only [L,A,B,left_coverage,leftCount,placed_cross,zero_add]
      have rA : v ∈ Set.range g₁ ↔ v ≠ q₁ (.inr ()) := hr₁ ▸ r₁ v
      have rB : v ∈ Set.range g₂ ↔ v ≠ x := hr₂ ▸ r₂ v
      have rr := newPair v i
      dsimp only [enc]
      fin_cases i <;> simp [extras,d,rA,rB,r₂,List.count_cons] at rr ⊢ <;> split_ifs <;> grind
    · simp only [L,A,B,left_coverage,leftCount,placed_new,zero_add,add_zero]
      fin_cases i <;> fin_cases j <;> simp [extras,label,enc]

end BHP.EvenThreeFour

namespace BHP

theorem one_ham_even3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (he : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (3*n-14)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 4) (hold : AlspachHolds (n-3)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_even3with4 hn he ha hh ht hp hold
  exact EvenThreeFour.extend hn he b hb

end BHP
end

/- MatchingFanTrade -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem fan_trade {k : ℕ} {U : Type*} {G : SimpleGraph U} (f : Fin k × Bool ↪ U)
    (c : Cycle G) (g : G →g completeGraph (Option U)) (hg : Function.Injective g)
    (gs : ∀ u, g u = some u)
    (hc : ∀ y, s(c.base,y) ∈ c.edges →
      ∃ (p q : Fin k × Bool), f p = c.base ∧ f q = y ∧ p.1 ≠ q.1) :
    ∃ B : Multiset (Cycle (completeGraph (Option U))),
      lengths B = Multiset.replicate (k-2) 3 + {5} + {c.length+1} ∧
      ∀ e, coverage B e = coverage (liftCycle g hg c ::ₘ indexedFamily (fanTriangle f)) e := by
  classical
  obtain ⟨x,y,P,H,hx,_,_,he,hl,hE⟩ := insert_vertex c
  obtain ⟨⟨i,b⟩,⟨j,d⟩,hi,hj,hne⟩ := hc y (by rw [← hx,he]; simp)
  change i ≠ j at hne
  have hx' : f (i,b) = x := hi.trans hx.symm
  let v : Fin 5 → Option U :=
    ![none,some (f (i,!b)),some (f (i,b)),some (f (j,d)),some (f (j,!d))]
  have inj : Function.Injective v := by
    clear * - f i j hne b d v
    intro a c h
    fin_cases a <;> fin_cases c <;> simp_all [v,f.injective.eq_iff,Ne.symm hne]
  obtain ⟨K,hK,hKE⟩ := CycleTrade.pentagon ⟨v,inj⟩
  change K.edges = [s(none,some (f (i,!b))),s(some (f (i,!b)),some (f (i,b))),
    s(some (f (i,b)),some (f (j,d))),s(some (f (j,d)),some (f (j,!d))),s(some (f (j,!d)),none)] at hKE
  let un := (Finset.univ : Finset (Fin k)).val
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem (show i ∈ un from (Finset.mem_val.mpr (Finset.mem_univ i)))
  have hjr : j ∈ R := by
    have h : j ∈ un := Finset.mem_val.mpr (Finset.mem_univ j)
    rw [hr,Multiset.mem_cons] at h
    exact h.resolve_left hne.symm
  obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem hjr
  let L := S.map (fanTriangle f)
  have hsplit : indexedFamily (fanTriangle f) = fanTriangle f i ::ₘ fanTriangle f j ::ₘ L := by
    change un.map _ = _
    rw [hr,hs,Multiset.map_cons,Multiset.map_cons]
  have cards : S.card = k-2 := by
    have hc' : un.card = k := by simp [un]
    rw [hr,hs,Multiset.card_cons,Multiset.card_cons] at hc'
    omega
  have hlen : lengths L = Multiset.replicate (k-2) 3 := by
    change Multiset.map SimpleGraph.Cycle.length (S.map (fanTriangle f)) = _
    rw [Multiset.map_map,← cards]
    rw [show (SimpleGraph.Cycle.length ∘ fanTriangle f) = fun _ => 3 from funext (fun _ => rfl)]
    exact Multiset.map_const' _ _
  have hold : (liftCycle g hg c).edges = s(some x,some y) :: P.map (Sym2.map some) := by
    change (c.walk.map g).edges = _
    rw [Walk.edges_map]
    change c.edges.map (Sym2.map (⇑g)) = _
    rw [show (⇑g) = some from funext gs,he]
    rfl
  have comb : (H.edges : Multiset (Sym2 (Option U))) + K.edges =
      ((liftCycle g hg c).edges : Multiset (Sym2 (Option U))) + (fanTriangle f i).edges + ((fanTriangle f j).edges : Multiset (Sym2 (Option U))) := by
    rw [hE,hKE,hold,fanTriangle_edges,fanTriangle_edges,← hx',← hj]
    cases b <;> cases d <;>
      simp only [Bool.not_false,Bool.not_true,← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,
        add_zero,Sym2.eq_swap] <;> abel
  refine ⟨H ::ₘ K ::ₘ L,?_,fun e => ?_⟩
  · have consL (a : Cycle (completeGraph (Option U))) (D) :
        lengths (a ::ₘ D) = a.length ::ₘ lengths D := Multiset.map_cons ..
    rw [consL,consL,hlen,hl,hK]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have flag (z : Cycle (completeGraph (Option U))) :
        (if e ∈ z.edges then 1 else 0) = (z.edges : Multiset (Sym2 (Option U))).count e := by
      rw [Multiset.coe_count]
      split_ifs with h
      · exact (List.count_eq_one_of_mem (l := z.edges) z.isCycle.edges_nodup h).symm
      · exact (List.count_eq_zero_of_not_mem h).symm
    have co := congrArg (Multiset.count e) comb
    simp only [Multiset.count_add] at co
    simp only [hsplit,coverage_cons,← Nat.add_assoc]
    apply congrArg (· + coverage L e)
    simp only [← flag] at co
    split_ifs at co ⊢ <;> omega

end BHP
end

/- AvoidVertex -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem rebase_away {U : Type*} {G : SimpleGraph U} (c : Cycle G) (z : U) (hlen : 4 ≤ c.length) :
    ∃ d : Cycle G, d.length = c.length ∧ (∀ e, e ∈ d.edges ↔ e ∈ c.edges) ∧
      d.base ≠ z ∧ s(d.base,z) ∉ d.edges := by
  classical
  let m := c.length
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let f := cyclicVertex c (m := m) rfl
  have hsize : 4 ≤ m := hlen
  have hs (i : Fin m) : (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1 := by
    have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
    rw [Fin.val_add,h1]
    split_ifs with h
    · rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have exists_i : ∃ i : Fin m, f i ≠ z ∧ s(f i,z) ∉ c.edges := by
    by_cases hz : z ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hz
      have h2 : i+1+1 ≠ i := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have h3 : i+1+1+1 ≠ i := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have hdiff : i+1+1 ≠ i+1 := by
        intro eq
        have hh := congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      refine ⟨i+1+1,f.injective.ne h2,?_⟩
      intro hm
      obtain ⟨j,hj⟩ := (cyclic_edges c (m := m) rfl _).mp hm
      change s(f j,f (j+1)) = s(f (i+1+1),f i) at hj
      simp only [Sym2.eq_iff,f.injective.eq_iff] at hj
      grind
    · refine ⟨0,(fun h => hz ⟨0,h⟩),?_⟩
      intro hm
      obtain ⟨j,hj⟩ := (cyclic_edges c (m := m) rfl _).mp hm
      rcases Sym2.eq_iff.mp hj with h|h
      · exact hz ⟨j+1,h.2⟩
      · exact hz ⟨j,h.1⟩
  obtain ⟨i,hi,he⟩ := exists_i
  have hmem : f i ∈ c.walk.support := c.walk.getVert_mem_support i.val
  let d : Cycle G := ⟨f i,c.walk.rotate (f i) hmem,c.isCycle.rotate hmem⟩
  have edge (e) : e ∈ d.edges ↔ e ∈ c.edges := (c.walk.rotate_edges _ hmem).perm.mem_iff
  exact ⟨d,Walk.length_rotate ..,edge,hi,fun hh => he ((edge _).mp hh)⟩

end BHP
end

/- EvenHamTriangle -/
section
namespace BHP.EvenHamTriangle
open SimpleGraph AlspachConjecture

private def extraPair (ι : Type*) : Option ((ι × Bool) ⊕ Unit) ≃ Option ι × Bool where
  toFun
    | none => (none,false)
    | some (.inr _) => (none,true)
    | some (.inl (i,b)) => (some i,b)
  invFun
    | (none,false) => none
    | (none,true) => some (.inr ())
    | (some i,b) => some (.inl (i,b))
  left_inv := by rintro (_| (⟨_,_⟩|⟨⟩)) <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_)⟩ <;> rfl

private def apart {V T : Type*} (p : V → T) : SimpleGraph V where
  Adj x y := p x ≠ p y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

set_option maxHeartbeats 1200000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Multiset ℕ)
    (hb : Realizes (n-1) ((b + {n-1}) + {n-2})) :
    Realizes n (b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n})) := by
  classical
  obtain ⟨t,ht⟩ := he
  obtain ⟨C,hC,hl⟩ := hb.1 ⟨t-1,by omega⟩
  obtain ⟨c,D,rfl,hcl,hD⟩ := extract_cycle hl
  obtain ⟨E,hE,hLE⟩ := remove_cycle_decomposition hC
  let k := (n-2)/2
  have hlen : c.length = 2*k := by dsimp [k]; omega
  obtain ⟨f,g,hr,hcy,hdis⟩ := alternating_pairs c hlen
  obtain ⟨q,hq⟩ := extend_labels (B := Unit) f (by simp [k]; omega)
  let enc := (Equiv.optionCongr q.symm).trans (extraPair (Fin k))
  let tag (x) := (enc x).1
  have tagN : tag none = none := rfl
  have tagL (i : Fin k) (v) : tag (some (q (.inl (i,v)))) = some i := by
    change ((extraPair _) (some (q.symm (q (.inl (i,v)))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have tagR : tag (some (q (.inr ()))) = none := by
    change ((extraPair _) (some (q.symm (q (.inr ()))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have hRange (x) : x ∈ Set.range g ↔ tag (some x) ≠ none := by
    rw [← hr]
    obtain ⟨(⟨i,v⟩|⟨⟩),rfl⟩ := q.surjective x
    · simp [tagL,Set.mem_range,← hq]
    · simp [tagR,Set.mem_range,← hq]
  have hPair (x y) (hne : x ≠ y) :
      (∃ i, pairEdge f i = s(x,y)) ↔ tag (some x) = tag (some y) := by
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩ := q.surjective y <;>
      simp [pairEdge,← hq,tagL,tagR] at hne ⊢ <;> grind
  let old : withoutCycle c →g completeGraph (Option (Fin (n-1))) :=
    ⟨some,fun h => fun h' => h.1 (Option.some.inj h')⟩
  have hi : Function.Injective old := Option.some_injective _
  let T := indexedFamily (fanTriangle g)
  have hTc (u v) : coverage T s(u,v) = if fanRegion g u v then 1 else 0 := indexed_matching_fan g u v
  obtain ⟨H,R,eqE,hH,hR⟩ := extract_cycle (hLE.trans hD)
  subst E
  let z := q (.inr ())
  obtain ⟨d,hd,hed,hbase,haway⟩ := rebase_away H z (by omega)
  have covered (u : Fin (n-1)) (hu : u ≠ z) : ∃ p, g p = u := by
    change u ∈ Set.range g
    rw [← hr]
    obtain ⟨a,rfl⟩ := q.surjective u
    cases a with
    | inl p => exact ⟨p,(hq p).symm⟩
    | inr u => cases u; exact (hu rfl).elim
  have select (y) (hy : s(d.base,y) ∈ d.edges) : ∃ p t, g p = d.base ∧ g t = y ∧ p.1 ≠ t.1 := by
    obtain ⟨p,hp⟩ := covered _ hbase
    obtain ⟨t,ht'⟩ := covered y (fun hh => haway (hh ▸ hy))
    refine ⟨p,t,hp,ht',?_⟩
    intro eq
    have hadj := d.walk.edges_subset_edgeSet hy
    change d.base ≠ y ∧ s(d.base,y) ∉ c.edges at hadj
    have hdif : p ≠ t := fun heq => hadj.1 (hp.symm.trans ((congrArg g heq).trans ht'))
    rcases p with ⟨i,bi⟩
    rcases t with ⟨j,bj⟩
    change i = j at eq
    subst j
    have hmem := (hcy s(d.base,y)).2
    apply hadj.2 (hmem (.inr ⟨i,?_⟩))
    cases bi <;> cases bj <;> simp_all [pairEdge]
  obtain ⟨S,hSL,hSC⟩ := fan_trade g d old hi (fun _ => rfl) select
  let P := (H ::ₘ R).map (liftCycle old hi) + T
  have hp (x y) : coverage P s(x,y) = if tag x ≠ tag y then 1 else 0 := by
    rw [show coverage P s(x,y) = _ from coverage_add ..,coverage_lift old hi hE,hTc]
    simp only [image_edge_iff]
    have app (x) : old x = some x := rfl
    have adj (x y) : (withoutCycle c).Adj x y ↔ x ≠ y ∧ s(x,y) ∉ c.edges := Iff.rfl
    simp only [app,adj,hcy]
    cases x with
    | none =>
      cases y with
      | none => simp [fanRegion]
      | some y => simp [fanRegion,hRange,tagN,ne_comm]
    | some x =>
      cases y with
      | none => simp [fanRegion,hRange,tagN]
      | some y =>
        by_cases hne : x = y
        · subst y
          have hh : ¬ ∃ i, pairEdge g i = s(x,x) := by
            rintro ⟨i,hh⟩
            rcases Sym2.eq_iff.mp hh with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
              exact Bool.false_ne_true (congrArg Prod.snd (g.injective (h.trans h'.symm)))
          simp [fanRegion,hh]
        · by_cases hm : ∃ i, pairEdge f i = s(x,y)
          · obtain ⟨i,heq⟩ := hm
            have hg : ¬ ∃ j, pairEdge g j = s(x,y) := by
              rintro ⟨j,hj⟩
              exact hdis i j (heq.trans hj.symm)
            have ht' := (hPair x y hne).mp ⟨i,heq⟩
            have hfPair : ∃ j, pairEdge f j = s(x,y) := ⟨i,heq⟩
            have hno : ¬ ∃ u v : Fin (n-1), some u = some x ∧ some v = some y ∧ u ≠ v ∧
                ¬ ((∃ j, pairEdge f j = s(u,v)) ∨ ∃ j, pairEdge g j = s(u,v)) := by
              rintro ⟨u,v,hu,hv,_,h⟩
              exact h (Option.some.inj hu ▸ Option.some.inj hv ▸ Or.inl hfPair)
            rw [if_neg hno,if_neg (show ¬fanRegion g (some x) (some y) from hg),if_neg (not_not_intro ht')]
          · have ht' := mt (hPair x y hne).mpr hm
            by_cases hg : ∃ j, pairEdge g j = s(x,y) <;> simp [fanRegion,hg,hm,ht',hne]
  let W := R.map (liftCycle old hi) + S
  have equal (e) : coverage W e = coverage P e := by
    have eh : e ∈ (liftCycle old hi d).edges ↔ e ∈ (liftCycle old hi H).edges := by
      change e ∈ (d.walk.map old).edges ↔ e ∈ (H.walk.map old).edges
      simp only [Walk.edges_map,List.mem_map]
      exact exists_congr (fun a => and_congr_left (fun _ => hed a))
    by_cases hm : e ∈ (liftCycle old hi H).edges <;>
      simp only [W,P,T,coverage_add,hSC,Multiset.map_cons,coverage_cons,eh,hm,if_true,if_false] <;> omega
  obtain ⟨B,hB,hLB⟩ := realize_packing (H := apart tag) W (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [equal,mem_edgeSet,apart] using hp x y)
  have plen : lengths W = b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n}) := by
    have lW : lengths W = lengths (R.map (liftCycle old hi)) + lengths S := Multiset.map_add ..
    rw [lW,lengths_lift,hR,hSL,hd,hH,show k-2 = (n-6)/2 by dsimp [k]; omega,
      show n-1+1 = n by omega]
  refine ⟨?_,fun _ I hI => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr'⟩ := matching_coordinates I hI
    let s : Option (Fin k) ≃ Fin (n/2) := Fintype.equivOfCardEq (by simp [k]; omega)
    let z := enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
    refine transport_decomposition z ?_ hB (hLB.trans plen)
    intro u v
    change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v ∧ ¬ I.Adj (r (s (enc u).1,(enc u).2))
      (r (s (enc v).1,(enc v).2))
    rw [hr',z.injective.ne_iff,s.injective.eq_iff]
    constructor
    · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
    · rintro ⟨h,hh⟩ heq
      exact hh ⟨heq,fun hv => h (enc.injective (Prod.ext heq hv))⟩

end BHP.EvenHamTriangle

namespace BHP

theorem one_ham_even3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (he : Even n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-6)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 5) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_even3with5 hn he ha hh ht hp hold
  exact EvenHamTriangle.extend hn he b (by convert hb using 1; ac_rfl)

end BHP
end

/- OrderedPolygon -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem ordered_polygon {m : ℕ} [NeZero m] (hm : 3 ≤ m) {V : Type*} (f : Fin m ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = m ∧
      ∀ e, e ∈ c.edges ↔ ∃ i, s(f i,f (i+1)) = e := by
  obtain ⟨c,hl⟩ : ∃ c : Cycle (cycleGraph m), c.length = m := by
    obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
    exact ⟨⟨0,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩,cycleGraph.length_cycle⟩
  let q := Equiv.ofBijective (cyclicVertex c hl)
    (Finite.injective_iff_bijective.mp (cyclicVertex c hl).injective)
  let g : cycleGraph m →g completeGraph V := ⟨fun x => f (q.symm x),
    fun h => f.injective.ne (q.symm.injective.ne h.ne)⟩
  have hg : Function.Injective g := f.injective.comp q.symm.injective
  refine ⟨liftCycle g hg c,(Walk.length_map ..).trans hl,fun e => ?_⟩
  change e ∈ (c.walk.map g).edges ↔ _
  rw [Walk.edges_map,List.mem_map]
  have apply_q (i : Fin m) : g (cyclicVertex c hl i) = f i := by
    change f (q.symm (q i)) = f i
    simp
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,rfl⟩ := (cyclic_edges c hl d).mp hd
    exact ⟨i,by simp [apply_q]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(cyclic_edges c hl _).mpr ⟨i,rfl⟩,by simp [apply_q]⟩

theorem ordered_edge {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x y : Fin m} (hxy : x < y) :
    (∃ i : Fin m, s(i,i+1) = s(x,y)) ↔ x.val+1 = y.val ∨ x.val = 0 ∧ y.val+1 = m := by
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  have step (i : Fin m) : (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1 := by
    rw [Fin.val_add,h1]
    split_ifs with h
    · rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨i,⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> have hz := congrArg Fin.val h <;> rw [step] at hz <;>
      change _ < _ at hxy <;> split_ifs at hz <;> omega
  · rintro (h|⟨h,h'⟩)
    · exact ⟨x,Or.inl ⟨rfl,Fin.ext (by rw [step]; split_ifs <;> omega)⟩⟩
    · exact ⟨y,Or.inr ⟨rfl,Fin.ext (by rw [step,if_pos h',h])⟩⟩

end BHP
end

/- HamTrianglePentagon -/
section
namespace BHP.HamTrianglePentagon
open SimpleGraph AlspachConjecture

def parts (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def mate {k} (p : Fin k × Bool) := (p.1,!p.2)

private def pentEdges {k} (x y : Fin k × Bool) : List (Sym2 (Option (Fin k × Bool))) :=
  [s(none,some (mate x)),s(some (mate x),some x),s(some x,some y),
   s(some y,some (mate y)),s(some (mate y),none)]

private theorem patch {k} (x y : Fin k × Bool) (hxy : x.1 ≠ y.1) :
    ∃ c : Cycle (completeGraph (Option (Fin k × Bool))), c.length = 5 ∧ c.edges = pentEdges x y := by
  let f : Fin 5 → Option (Fin k × Bool) := ![none,some (mate x),some x,some y,some (mate y)]
  have inj : Function.Injective f := by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    change i ≠ j at hxy
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [f,mate,Ne.symm hxy]
  exact CycleTrade.pentagon ⟨f,inj⟩

private abbrev remaining {k} (x y : Fin k × Bool) :=
  {i : Fin k // i ≠ x.1 ∧ i ≠ y.1}

private def others {k} (x y : Fin k × Bool) : remaining x y × Bool ↪ Fin k × Bool :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl Bool)

private theorem card_other {k} {x y : Fin k × Bool} (hxy : x.1 ≠ y.1) :
    Fintype.card (remaining x y) = k-2 := by
  classical
  let s : Finset (Fin k) := {x.1,y.1}
  have eq : remaining x y ≃ (sᶜ : Finset (Fin k)) := Equiv.subtypeEquivProp (by simp [s])
  rw [Fintype.card_congr eq,Fintype.card_coe,Finset.card_compl]
  simp [s,hxy]

private theorem region_old {k} (x y u v : Fin k × Bool) :
    fanRegion (others x y) (some u) (some v) ↔
      u.1 ≠ x.1 ∧ u.1 ≠ y.1 ∧ u.1 = v.1 ∧ u.2 ≠ v.2 := by
  change (∃ i : remaining x y, s((i.val,false),(i.val,true)) = s(u,v)) ↔ _
  constructor
  · rintro ⟨i,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [i.property.1,i.property.2]
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨⟨u.1,h1,h2⟩,?_⟩
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    cases b <;> cases c <;> simp_all

private theorem region_new {k} (x y u : Fin k × Bool) :
    fanRegion (others x y) none (some u) ↔ u.1 ≠ x.1 ∧ u.1 ≠ y.1 := by
  change (∃ p, (others x y) p = u) ↔ _
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    exact i.property
  · exact fun h => ⟨(⟨u.1,h⟩,u.2),rfl⟩

private theorem matched {k} (p u v : Fin k × Bool) (hne : u ≠ v) :
    s(mate p,p) = s(u,v) ↔ u.1 = p.1 ∧ v.1 = p.1 := by
  rcases p with ⟨i,b⟩
  rcases u with ⟨j,c⟩
  rcases v with ⟨l,d⟩
  cases b <;> cases c <;> cases d <;> simp_all [mate] <;> grind

private def Trade {k} (c : Cycle (parts k)) (long short : ℕ) : Prop :=
  ∀ x y P (H Q : Cycle (completeGraph (Option (Fin k × Bool)))),
    x = c.base → x.1 ≠ y.1 → c.edges = s(x,y) :: P → H.length = c.length+1 →
    H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some) →
    Q.length = 5 → Q.edges = pentEdges x y →
    ∃ J K : Cycle (completeGraph (Option (Fin k × Bool))), J.length = long ∧ K.length = short ∧
      (J.edges : Multiset (Sym2 (Option (Fin k × Bool)))) + K.edges =
        (H.edges : Multiset (Sym2 (Option (Fin k × Bool)))) + Q.edges

set_option maxHeartbeats 800000 in
private theorem assemble {k} {D : Multiset (Cycle (parts k))}
    {c : Cycle (parts k)} (hC : open Classical in IsCycleDecomposition _ (c ::ₘ D)) :
    ∀ {long short}, Trade c long short →
    ∃ B : Multiset (Cycle (completeGraph (Option (Fin k × Bool)))),
      (open Classical in IsCycleDecomposition _ B) ∧
      lengths B = lengths D + (Multiset.replicate (k-2) 3 + {short} + {long}) := by
  classical
  intro long short trade
  obtain ⟨x,y,P,H,hbase,hxy,hnP,hOld,hH,hEdges⟩ := insert_vertex c
  change x.1 ≠ y.1 at hxy
  obtain ⟨Q,hQ,hEqQ⟩ := patch x y hxy
  have hQE (e) : e ∈ Q.edges ↔ s(none,some (mate x)) = e ∨ s(some (mate x),some x) = e ∨
      s(some x,some y) = e ∨ s(some y,some (mate y)) = e ∨ s(some (mate y),none) = e := by
    rw [hEqQ]
    simp only [pentEdges,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  obtain ⟨T,hT,hTE⟩ := matching_fan (others x y)
  let g : parts k →g completeGraph (Option (Fin k × Bool)) :=
    ⟨some,fun h => (Option.some_injective _).ne h.ne⟩
  have hg : Function.Injective g := Option.some_injective _
  let E := D.map (liftCycle g hg)
  let B := H ::ₘ Q ::ₘ (E+T)
  have old_im (u v : Fin k × Bool) :
      (∃ d ∈ (parts k).edgeSet, d.map g = s(some u,some v)) ↔ u.1 ≠ v.1 := by
    rw [image_edge_iff]
    change (∃ a b, some a = some u ∧ some b = some v ∧ a.1 ≠ b.1) ↔ _
    simp
  have adj_im (u : Fin k × Bool) :
      ¬ ∃ d ∈ (parts k).edgeSet, d.map g = s(none,some u) := by
    rw [image_edge_iff]
    simp [g]
  have mem (L : List (Sym2 (Fin k × Bool))) (u v : Fin k × Bool) :
      s(some u,some v) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L :=
    by
      change (Sym2.map some s(u,v)) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L
      exact List.mem_map_of_injective (Sym2.map.injective (Option.some_injective _))
  have not_mem (L : List (Sym2 (Fin k × Bool))) (u : Fin k × Bool) :
      s(none,some u) ∉ L.map (Sym2.map some) := by
    rintro h
    obtain ⟨z,_,hz⟩ := List.mem_map.mp h
    induction z using Sym2.ind with
    | h p q => simp at hz
  have oldEdges : (liftCycle g hg c).edges = c.edges.map (Sym2.map some) := Walk.edges_map ..
  have both (u v : Fin k × Bool) (huv : u ≠ v) : coverage B s(some u,some v) = 1 := by
    have oc := coverage_lift g hg hC s(some u,some v)
    simp only [Multiset.map_cons,coverage_cons,oldEdges,mem,hOld,List.mem_cons,old_im] at oc
    change (if _ then 1 else 0) + coverage E _ = _ at oc
    have qeq : s(some u,some v) ∈ Q.edges ↔ s(x,y) = s(u,v) ∨
        (u.1 = x.1 ∧ v.1 = x.1) ∨ (u.1 = y.1 ∧ v.1 = y.1) := by
      rw [hQE]
      have inj (a b : Fin k × Bool) : s(some a,some b) = s(some u,some v) ↔ s(a,b) = s(u,v) :=
        (Sym2.map.injective (Option.some_injective _)).eq_iff (a := s(a,b)) (b := s(u,v))
      simp only [inj,matched _ _ _ huv,show s(y,mate y) = s(mate y,y) from Sym2.eq_swap]
      have hz (p : Fin k × Bool) : s(none,some p) ≠ s(some u,some v) := by simp
      simp only [hz,show s(some (mate y),none) = s(none,some (mate y)) from Sym2.eq_swap,false_or,or_false]
      tauto
    have hHam : s(some u,some v) ∈ H.edges ↔ s(u,v) ∈ P := by
      simp [hEdges,mem]
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [coverage_cons,coverage_add,hTE,region_old,hHam,qeq]
    have hne : u.1 = v.1 → u.2 ≠ v.2 := fun h h' => huv (Prod.ext h h')
    by_cases eq : s(x,y) = s(u,v)
    · have hnp : s(u,v) ∉ P := eq ▸ hnP
      have hdiff : u.1 ≠ v.1 := by rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
      have hr : s(u,v) = s(x,y) := eq.symm
      split_ifs at oc ⊢ <;> grind
    · have hr := Ne.symm eq
      split_ifs at oc ⊢ <;> grind
  have cross (u : Fin k × Bool) : coverage B s(none,some u) = 1 := by
    have oc := coverage_lift g hg hC s(none,some u)
    simp only [Multiset.map_cons,coverage_cons,oldEdges,not_mem,adj_im,if_false,zero_add] at oc
    change coverage E _ = 0 at oc
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [coverage_cons,coverage_add,hTE,region_new,oc,hEdges,List.mem_cons,not_mem,hQE]
    clear * - x y u hxy
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,d⟩
    rcases u with ⟨l,z⟩
    change i ≠ j at hxy
    by_cases hi : l = i <;> by_cases hj : l = j
    all_goals cases b <;> cases d <;> cases z <;> simp_all [mate] <;> grind
  obtain ⟨J,K,hj,hk,htrade⟩ := trade x y P H Q hbase hxy hOld hH hEdges hQ hEqQ
  refine ⟨J ::ₘ K ::ₘ (E+T),(decomposition_iff_coverage _).mpr ?_,?_⟩
  · intro e he
    rw [pair_trade _ _ _ _ htrade]
    induction e using Sym2.ind with
    | h u v =>
      have hne : u ≠ v := mem_edgeFinset.mp he
      cases u with
      | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v => exact cross v
      | some u =>
        cases v with
        | none => simpa only [Sym2.eq_swap] using cross u
        | some v => exact both _ _ (fun h => hne (congrArg some h))
  · have cL (d : Cycle (completeGraph (Option (Fin k × Bool)))) (A) :
        lengths (d ::ₘ A) = d.length ::ₘ lengths A := Multiset.map_cons ..
    have lET : lengths (E+T) = lengths E + lengths T := Multiset.map_add ..
    rw [cL,cL,lET,hT,card_other hxy,hk,hj]
    change _ ::ₘ _ ::ₘ (lengths (D.map _) + _) = _
    rw [lengths_lift]
    simp only [← Multiset.singleton_add]
    ac_rfl

private theorem near_trade {k} (c : Cycle (parts k)) (hw : mate c.base ∉ c.walk.support) :
    Trade c (c.length+2) 4 := by
  intro x y P H Q hbase hxy hc hH hHE hQ hQE
  subst x
  obtain ⟨y',P',J,_,_,hc',hj,hJE⟩ := insert_two_vertices c (mate c.base) hw
  have eq := List.cons.inj (hc'.symm.trans hc)
  have ey : y' = y := by rcases Sym2.eq_iff.mp eq.1 with h|h <;> grind
  subst y'
  have ep : P' = P := eq.2
  subst P'
  let f : Fin 4 → Option (Fin k × Bool) := ![none,some c.base,some y,some (mate y)]
  have inj : Function.Injective f := by
    intro u v h
    have ha : c.base ≠ y := fun he => hxy (he ▸ rfl)
    have hb : c.base ≠ mate y := fun he => hxy (show c.base.1 = (mate y).1 from congrArg Prod.fst he)
    have hd : y ≠ mate y := by rcases y with ⟨i,b⟩; cases b <;> simp [mate]
    fin_cases u <;> fin_cases v <;> simp_all [f,Ne.symm ha,Ne.symm hb,Ne.symm hd]
  obtain ⟨K,hk,hKE⟩ := CycleTrade.square ⟨f,inj⟩
  refine ⟨J,K,hj,hk,?_⟩
  rw [hJE,hKE,hHE,hQE]
  change ((s(some c.base,some (mate c.base)) :: s(some (mate c.base),none) :: s(none,some y) ::
    List.map (Sym2.map some) P) : Multiset (Sym2 (Option (Fin k × Bool)))) +
    ([s(none,some c.base),s(some c.base,some y),s(some y,some (mate y)),s(some (mate y),none)] : List (Sym2 (Option (Fin k × Bool)))) = _
  simp only [pentEdges,← Multiset.cons_coe,← Multiset.singleton_add]
  rw [show s(some c.base,some (mate c.base)) = s(some (mate c.base),some c.base) from Sym2.eq_swap,
    show s(some (mate c.base),none) = s(none,some (mate c.base)) from Sym2.eq_swap,
    show s(none,some c.base) = s(some c.base,none) from Sym2.eq_swap]
  ac_rfl

private theorem rotate_missing {k} {c : Cycle (parts k)} {D : Multiset (Cycle (parts k))}
    (hC : open Classical in IsCycleDecomposition _ (c ::ₘ D))
    (hl : c.length+1 = Fintype.card (Fin k × Bool)) :
    ∃ c' : Cycle (parts k), (open Classical in IsCycleDecomposition _ (c' ::ₘ D)) ∧
      c'.length = c.length ∧ mate c'.base ∉ c'.walk.support := by
  classical
  obtain ⟨w,hw,unique⟩ := unique_missing c hl
  have hin : mate w ∈ c.walk.support := by
    by_contra h
    have eq := unique _ h
    rcases w with ⟨i,b⟩
    cases b <;> simp [mate] at eq
  let d : Cycle (parts k) := ⟨mate w,c.walk.rotate (mate w) hin,c.isCycle.rotate hin⟩
  have he (e) : e ∈ d.edges ↔ e ∈ c.edges := (c.walk.rotate_edges _ hin).perm.mem_iff
  refine ⟨d,(decomposition_iff_coverage _).mpr ?_,Walk.length_rotate ..,?_⟩
  · intro e hm
    have h := (decomposition_iff_coverage _).mp hC e hm
    by_cases hmem : e ∈ c.edges <;> simpa only [coverage_cons,he,hmem,if_false,if_true] using h
  · change mate (mate w) ∉ (c.walk.rotate _ hin).support
    have inv : mate (mate w) = w := by rcases w with ⟨i,b⟩; cases b <;> rfl
    simpa only [inv,Walk.mem_support_rotate_iff] using hw

theorem odd_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Multiset ℕ)
    (h : Realizes (n-1) (b+{n-1})) :
    Realizes n (b+(Multiset.replicate ((n-5)/2) 3 + {5} + {n})) := by
  classical
  obtain ⟨k,hk⟩ := ho
  let q : Fin (n-1) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨C,hC,hL⟩ := h.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have adj (u v : Fin (n-1)) :
      (completeGraph _ \ (pairMatching q).spanningCoe).Adj u v ↔ (parts k).Adj (q u) (q v) := by
    change (u ≠ v ∧ ¬ ((q u).1 = (q v).1 ∧ (q u).2 ≠ (q v).2)) ↔ (q u).1 ≠ (q v).1
    constructor
    · exact fun hh h => hh.2 ⟨h,fun h' => hh.1 (q.injective (Prod.ext h h'))⟩
    · exact fun hh => ⟨fun h => hh (h ▸ rfl),fun h => hh h.1⟩
  obtain ⟨C',hC',hl'⟩ := transport_decomposition q adj hC hL
  obtain ⟨c,D,rfl,hl,hD⟩ := extract_cycle hl'
  have trade : Trade c (c.length+1) 5 := by
    intro x y P H Q _ _ _ hl _ hq _
    exact ⟨H,Q,hl,hq,rfl⟩
  obtain ⟨B,hB,hBL⟩ := assemble hC' trade
  let r : Option (Fin k × Bool) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB ?_,?_⟩
  · rw [hBL,hD,hl,show k-2 = (n-5)/2 by omega,show n-1+1 = n by omega]
  · rintro ⟨j,hj⟩
    omega

theorem odd_square_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Multiset ℕ)
    (h : Realizes (n-1) (b+{n-2})) :
    Realizes n (b+(Multiset.replicate ((n-5)/2) 3 + {4} + {n})) := by
  classical
  obtain ⟨k,hk⟩ := ho
  let q : Fin (n-1) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨C,hC,hL⟩ := h.2 ⟨k,by omega⟩ (pairMatching q) (pairMatching_perfect q)
  have adj (u v : Fin (n-1)) :
      (completeGraph _ \ (pairMatching q).spanningCoe).Adj u v ↔ (parts k).Adj (q u) (q v) := by
    change (u ≠ v ∧ ¬ ((q u).1 = (q v).1 ∧ (q u).2 ≠ (q v).2)) ↔ (q u).1 ≠ (q v).1
    constructor
    · exact fun hh h => hh.2 ⟨h,fun h' => hh.1 (q.injective (Prod.ext h h'))⟩
    · exact fun hh => ⟨fun h => hh (h ▸ rfl),fun h => hh h.1⟩
  obtain ⟨C',hC',hl'⟩ := transport_decomposition q adj hC hL
  obtain ⟨c,D,rfl,hl,hD⟩ := extract_cycle hl'
  obtain ⟨d,hd,hlen,hm⟩ := rotate_missing hC' (by simp [hl]; omega)
  obtain ⟨B,hB,hBL⟩ := assemble hd (near_trade d hm)
  let r : Option (Fin k × Bool) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB ?_,?_⟩
  · rw [hBL,hD,hlen,hl,show k-2 = (n-5)/2 by omega,show n-2+2 = n by omega]
  · rintro ⟨j,hj⟩
    omega

end BHP.HamTrianglePentagon

namespace BHP

theorem one_ham_odd3with5 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 5) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_odd3with5 hn ho ha hh ht hp hold
  exact HamTrianglePentagon.odd_extension hn ho b hb

theorem one_ham_odd3with4 {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n) (ho : Odd n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : (n-5)/2 ≤ a.count 3)
    (hp : 1 ≤ a.count 4) (hold : AlspachHolds (n-1)) : Realizes n a := by
  obtain ⟨b,rfl,hb⟩ := prepare_odd3with4 hn ho ha hh ht hp hold
  exact HamTrianglePentagon.odd_square_extension hn ho b hb

end BHP
end

/- Thresholds -/
section
namespace BHP

private theorem tangent (n t : ℕ) : 2*t*n ≤ n*n + t*t := by
  have h : 2*(t:ℤ)*n ≤ (n:ℤ)*n + (t:ℤ)*t := by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h

private theorem odd_budget {n : ℕ} (h : Odd n) :
    2 * edgeBudget n + n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_pos (show Odd (2*k+1) from ⟨k, rfl⟩), Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  ring

private theorem even_budget {n : ℕ} (hn : 1 ≤ n) (h : Even n) :
    2 * edgeBudget n + 2*n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_neg (show ¬ Odd (k+k) by grind), Nat.choose_two_right]
  rw [show (k+k)*(k+k-1) = (k*(k+k-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h1 : 1 ≤ k+k-1 := by omega
  have h2 : k ≤ k*(k+k-1) := by simpa using Nat.mul_le_mul_left k h1
  have h3 : k*(k+k-1) + k = k*(k+k) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h4 : (k+k)*(k+k) = 2*(k*(k+k)) := by ring
  omega

private theorem middle_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5) := by
  refine ⟨middleSum_le ha (by intros; omega), ?_, ?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.five_gap h x
    omega

theorem zero_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-1)/2 ≤ a.count 3 ∨ (n+1)/2 ≤ a.count 4 ∨ (n-1)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have he := odd_budget ho
  have hk := (middle_bounds ha).1
  have ht := tangent n 15
  obtain ⟨k, hk'⟩ := ho
  omega

theorem zero_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-2)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ n-2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, _, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  obtain ⟨k, hk'⟩ := he
  omega

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

theorem one_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3 ∨ (n-3)/2 ≤ a.count 4 ∨ (3*n-11)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := odd_budget ho
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 15
  have ht' := tangent n 21
  obtain ⟨k, hk'⟩ := ho
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 19
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

theorem one_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ 2*n-9 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  have ht' := tangent n 24
  have ht'' := tangent n 28
  obtain ⟨k, hk'⟩ := he
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 26 ∧ (n = 24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

end BHP
end

/- SmallException -/
section
namespace BHP

theorem triangles_small_exception {n : ℕ} (hn : 15 ≤ n) (h1 : AlspachHolds (n-1))
    (h3 : AlspachHolds (n-3)) {t k : ℕ} (hk : k = 4 ∨ k = 5)
    {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 1)
    (heq : a = Multiset.replicate t 3 + {k} + {n}) : Realizes n a := by
  have counts (j : ℕ) (hj : j = 4 ∨ j = 5) :
      a.count j = if j = k then 1 else 0 := by
    rw [heq]
    simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
    split_ifs <;> omega
  have hf := counts 4 (Or.inl rfl)
  have hp := counts 5 (Or.inr rfl)
  have hs : ¬ Smallish n (a.count 4) (a.count 5) := by intro h; have := h.2.1; split_ifs at hp <;> omega
  rcases Nat.even_or_odd n with he|ho
  · have h := one_even_threshold hn he ha hh
    have ht : (3*n-14)/2 ≤ a.count 3 := by
      rcases h with h|h|h|h
      · exact (hs h).elim
      · exact h
      · split_ifs at hf <;> omega
      · split_ifs at hp <;> omega
    rcases hk with rfl|rfl
    · exact one_ham_even3with4 hn he ha hh ht (by simpa using hf.ge) h3
    · exact one_ham_even3with5 hn he ha hh (by omega) (by simpa using hp.ge) h1
  · have h := one_odd_threshold hn ho ha hh
    have ht : (n-5)/2 ≤ a.count 3 := by
      rcases h with h|h|h|h
      · exact (hs h).elim
      · exact h
      · split_ifs at hf <;> omega
      · split_ifs at hp <;> omega
    rcases hk with rfl|rfl
    · exact one_ham_odd3with4 hn ho ha hh ht (by simpa using hf.ge) h1
    · exact one_ham_odd3with5 hn ho ha hh ht (by simpa using hp.ge) h1

end BHP
end

/- BoseTriangles -/
section
namespace BHP.Bose
open SimpleGraph AlspachConjecture

abbrev Q (d : ℕ) := Fin (2*d+1)
abbrev P (d : ℕ) := Fin 3 × Q d
abbrev Pair (d : ℕ) := {p : Q d × Q d // p.1 < p.2}
abbrev Index (d : ℕ) := Fin 3 × Pair d

private theorem double_inj (d : ℕ) : Function.Injective (fun x : Q d => x+x) := by
  intro x y h
  have h' := congrArg Fin.val h
  simp only [Fin.val_add] at h'
  have normalize (a : Q d) : (a.val+a.val) % (2*d+1) =
      if a.val+a.val < 2*d+1 then a.val+a.val else a.val+a.val-(2*d+1) := by
    have := a.isLt
    split_ifs with hl
    · exact Nat.mod_eq_of_lt hl
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [normalize,normalize] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

private noncomputable def dbl (d : ℕ) : Q d ≃ Q d :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (double_inj d))

private def offset (d : ℕ) (l : Fin 3) : Q d := if l = 2 then 1 else 0

private noncomputable def top {d} (l : Fin 3) (a b : Q d) :=
  (dbl d).symm (a+b) + offset d l

private theorem top_iff {d} (l : Fin 3) (a b z : Q d) :
    top l a b = z ↔ a+b = (z-offset d l)+(z-offset d l) := by
  change (dbl d).symm (a+b) + _ = z ↔ a+b = (dbl d) (z-offset d l)
  rw [← eq_sub_iff_add_eq,(dbl d).symm_apply_eq]

private noncomputable def embed {d} (p : Index d) : Fin 3 → P d :=
  ![(p.1,p.2.val.1),(p.1,p.2.val.2),(p.1+1,top p.1 p.2.val.1 p.2.val.2)]

private theorem emb_inj {d} (p : Index d) : Function.Injective (embed p) := by
  intro x y eq
  have h := p.2.property.ne
  have hn : p.1 ≠ p.1+1 := by simp
  fin_cases x <;> fin_cases y <;> simp_all [embed,Ne.symm h,Ne.symm hn]

private noncomputable def tri {d} (p : Index d) : Cycle (completeGraph (P d)) :=
  liftCycle ⟨embed p,fun h => (emb_inj p).ne h⟩ (emb_inj p) triangle

private theorem tri_edges {d} (p : Index d) : (tri p).edges =
    [s((p.1,p.2.val.1),(p.1,p.2.val.2)),s((p.1,p.2.val.2),(p.1+1,top p.1 p.2.val.1 p.2.val.2)),
     s((p.1+1,top p.1 p.2.val.1 p.2.val.2),(p.1,p.2.val.1))] := rfl

private theorem flat {d} (p : Index d) (l : Fin 3) (x y : Q d) :
    s((l,x),(l,y)) ∈ (tri p).edges ↔
      p.1 = l ∧ ((x = p.2.val.1 ∧ y = p.2.val.2) ∨ (y = p.2.val.1 ∧ x = p.2.val.2)) := by
  rcases p with ⟨i,p⟩
  fin_cases i <;> fin_cases l <;> simp [tri_edges] <;> tauto

private theorem rising {d} (p : Index d) (l : Fin 3) (x z : Q d) :
    s((l,x),(l+1,z)) ∈ (tri p).edges ↔
      p.1 = l ∧ (x = p.2.val.1 ∨ x = p.2.val.2) ∧ top l p.2.val.1 p.2.val.2 = z := by
  rcases p with ⟨i,p⟩
  fin_cases i <;> fin_cases l <;> norm_num [tri_edges,Sym2.eq_iff] <;> grind

private theorem one_flat {d} (l : Fin 3) (x y : Q d) (hne : x ≠ y) :
    ∃! p : Index d, s((l,x),(l,y)) ∈ (tri p).edges := by
  have ordered (a b : Q d) (hlt : a < b) :
      ∃! p : Index d, s((l,a),(l,b)) ∈ (tri p).edges := by
    refine ⟨(l,⟨(a,b),hlt⟩),(flat ..).mpr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    rintro ⟨j,⟨⟨u,v⟩,huv⟩⟩ hp
    obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (flat ..).mp hp
    · rfl
    · exact (lt_asymm hlt huv).elim
  rcases lt_or_gt_of_ne hne with h|h
  · exact ordered x y h
  · simpa only [Sym2.eq_swap] using ordered y x h

private theorem rise_pair {d} (l : Fin 3) (x z : Q d) (p : Index d) :
    s((l,x),(l+1,z)) ∈ (tri p).edges ↔
      s((l,x),(l,(z-offset d l)+(z-offset d l)-x)) ∈ (tri p).edges := by
  rw [rising,flat,top_iff]
  constructor
  · rintro ⟨h,(ha|hb),he⟩
    · exact ⟨h,Or.inl ⟨ha,by rw [← he,ha]; abel⟩⟩
    · exact ⟨h,Or.inr ⟨by rw [← he,hb]; abel,hb⟩⟩
  · rintro ⟨h,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · exact ⟨h,Or.inl ha,by rw [← hb,← ha]; abel⟩
    · exact ⟨h,Or.inr hb,by rw [← ha,← hb]; abel⟩

private theorem miss {d} (l : Fin 3) (x z : Q d) :
    x = (z-offset d l)+(z-offset d l)-x ↔ x+offset d l = z := by
  rw [eq_sub_iff_add_eq,← eq_sub_iff_add_eq (a := x) (b := z)]
  exact (double_inj d).eq_iff

private def ord {q : ℕ} (j : Fin (3*q)) : Fin 3 × Fin q :=
  (⟨j.val%3, Nat.mod_lt _ (by decide)⟩, ⟨j.val/3,by have := j.isLt; omega⟩)

private theorem ord_inj (q) : Function.Injective (@ord q) := by
  intro i j h
  have a := congrArg (fun p : Fin 3 × Fin q => p.1.val) h
  have b := congrArg (fun p : Fin 3 × Fin q => p.2.val) h
  change i.val%3 = j.val%3 at a
  change i.val/3 = j.val/3 at b
  exact Fin.ext (by omega)

private theorem ord_surj (q) : Function.Surjective (@ord q) := by
  rintro ⟨a,b⟩
  have ha := a.isLt
  have hb := b.isLt
  exact ⟨⟨3*b.val+a.val,by omega⟩,Prod.ext (Fin.ext (by dsimp [ord]; omega)) (Fin.ext (by dsimp [ord]; omega))⟩

private def next {d} (p : P d) : P d := (p.1+1,p.2+offset d p.1)

private theorem ord_next {d} (hd : 1 ≤ d) (j : Fin (3*(2*d+1))) :
    ord (j+1) = next (ord j) := by
  have hj := j.isLt
  have h (n : ℕ) [NeZero n] (hn : 1 < n) (x : Fin n) :
      (x+1 : Fin n).val = if x.val+1 = n then 0 else x.val+1 := by
    rw [Fin.val_add,show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    split_ifs with e
    · rw [e,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  have h2 : (ord j).1 = 2 ↔ j.val%3 = 2 := Fin.ext_iff
  apply Prod.ext <;> apply Fin.ext
  · change (j+1).val%3 = ((ord j).1+1).val
    rw [h _ (by omega) j,h _ (by decide)]
    change _ = if j.val%3+1 = 3 then 0 else j.val%3+1
    split_ifs <;> omega
  · change (j+1).val/3 = ((ord j).2+offset d (ord j).1).val
    rw [h _ (by omega) j]
    by_cases e : (ord j).1 = 2
    · rw [offset,if_pos e,h _ (by omega)]
      have := h2.mp e
      change _ = if j.val/3+1 = 2*d+1 then 0 else j.val/3+1
      split_ifs <;> omega
    · rw [offset,if_neg e,add_zero]
      have := mt h2.mpr e
      change _ = j.val/3
      split_ifs <;> omega

private theorem pair_card (d : ℕ) : Fintype.card (Pair d) = (2*d+1)*d := by
  let e : Pair d ≃ (Σ j : Q d, Fin j.val) := {
    toFun := fun p => ⟨p.val.2,⟨p.val.1.val,p.property⟩⟩
    invFun := fun ⟨j,i⟩ => ⟨(⟨i.val,lt_trans i.isLt j.isLt⟩,j),i.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ => i),Finset.sum_range_id]
  simp only [Nat.add_sub_cancel]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)

private theorem count_one {d} (e : Sym2 (P d)) (h : ∃! p : Index d, e ∈ (tri p).edges) :
    coverage (indexedFamily tri) e = 1 := by
  classical
  obtain ⟨p,hp,hu⟩ := h
  rw [coverage_indexed,Finset.card_eq_one]
  exact ⟨p,Finset.ext (by intro j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton]; exact ⟨hu _,fun eq => eq ▸ hp⟩)⟩

theorem triangle_hamilton (d : ℕ) (hd : 1 ≤ d) :
    Realizes (3*(2*d+1)) (Multiset.replicate (3*((2*d+1)*d)) 3 + {3*(2*d+1)}) := by
  classical
  obtain ⟨H,hl,hE⟩ := ordered_polygon (show 3 ≤ 3*(2*d+1) by omega) ⟨ord,ord_inj _⟩
  have hedge (x y : P d) : s(x,y) ∈ H.edges ↔ next x = y ∨ next y = x := by
    rw [hE]
    constructor
    · rintro ⟨i,hi⟩
      change s(ord i,ord (i+1)) = s(x,y) at hi
      rw [ord_next hd] at hi
      rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · rintro (rfl|rfl)
      · obtain ⟨i,rfl⟩ := ord_surj _ x
        exact ⟨i,by change s(ord i,ord (i+1)) = _; rw [ord_next hd]⟩
      · obtain ⟨i,rfl⟩ := ord_surj _ y
        exact ⟨i,by change s(ord i,ord (i+1)) = _; rw [ord_next hd,Sym2.eq_swap]⟩
  let T := indexedFamily (@tri d)
  let B := H ::ₘ T
  have cross (l : Fin 3) (x z : Q d) : coverage B s((l,x),(l+1,z)) = 1 := by
    have h : s((l,x),(l+1,z)) ∈ H.edges ↔ x+offset d l = z := by
      rw [hedge]
      have h2 : l+1+1 ≠ l := by fin_cases l <;> decide
      simp [next,h2]
    rw [show B = H ::ₘ T from rfl,coverage_cons]
    by_cases hm : x+offset d l = z
    · rw [if_pos (h.mpr hm)]
      have e := (miss l x z).mpr hm
      have nop (p : Index d) : s((l,x),(l+1,z)) ∉ (tri p).edges := by
        rw [rise_pair,← e,flat]
        have := p.2.property.ne
        grind
      simp [T,coverage_indexed,nop]
    · rw [if_neg (mt h.mp hm),zero_add]
      apply count_one
      simpa only [rise_pair] using one_flat l x _ (mt (miss l x z).mp hm)
  have hB : IsCycleDecomposition _ B := by
    apply (decomposition_iff_coverage _).mpr
    intro e
    induction e using Sym2.ind with
    | h u v =>
      rcases u with ⟨l,x⟩
      rcases v with ⟨j,y⟩
      intro he
      have adj : (l,x) ≠ (j,y) := mem_edgeFinset.mp he
      by_cases hl' : l = j
      · subst j
        have hne : x ≠ y := fun hh => adj (hh ▸ rfl)
        have hnon : s((l,x),(l,y)) ∉ H.edges := by simp [hedge,next]
        rw [show B = H ::ₘ T from rfl,coverage_cons,if_neg hnon,zero_add]
        exact count_one _ (one_flat l x y hne)
      · have ar : l+1 = j ∨ j+1 = l := by exact (by decide : ∀ l j : Fin 3, l ≠ j → l+1 = j ∨ j+1 = l) l j hl'
        rcases ar with rfl|rfl
        · exact cross _ _ _
        · simpa only [Sym2.eq_swap] using cross j y x
  have hlen : lengths B = Multiset.replicate (3*((2*d+1)*d)) 3 + {3*(2*d+1)} := by
    rw [show lengths B = H.length ::ₘ lengths T from Multiset.map_cons ..]
    rw [hl,show lengths T = _ from lengths_indexed (@tri d) (k := 3) (fun _ => rfl)]
    simp [Index,pair_card,← Multiset.singleton_add,add_comm]
  let r : P d ≃ Fin (3*(2*d+1)) := Fintype.equivOfCardEq (by simp [P,Q])
  refine ⟨fun _ => transport_decomposition r (fun _ _ => r.injective.ne_iff.symm) hB hlen,?_⟩
  rintro ⟨i,hi⟩
  omega

end BHP.Bose
end

/- OddTriangleBase -/
section
namespace BHP

theorem odd_triangles_one_ham_of_total {n t : ℕ} (hn : 15 ≤ n) (ho : Odd n)
    {a : Multiset ℕ} (budget : a.sum = edgeBudget n)
    (shape : a = Multiset.replicate t 3 + {3} + {n}) : Realizes n a := by
  obtain ⟨k,hk⟩ := ho
  have hodd : Odd n := ⟨k,hk⟩
  rw [shape,edgeBudget,if_pos hodd,Nat.choose_two_right] at budget
  simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at budget
  have diff : n-1 = 2*k := by omega
  rw [diff,show n*(2*k) = n*k*2 by ring,Nat.mul_div_cancel _ (by decide)] at budget
  have square : n*n = 3*(2*t+2+n) := by nlinarith [congrArg (fun x : ℕ => x*n) hk]
  have rem := congrArg (fun x : ℕ => x%3) square
  change (n*n)%3 = (3*(2*t+2+n))%3 at rem
  rw [Nat.mul_mod] at rem
  have dvd : n%3 = 0 := by
    have hzero : (n%3 * (n%3))%3 = 0 := rem.trans (Nat.mul_mod_right ..)
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
    · exact h
    · rw [h] at hzero; contradiction
    · rw [h] at hzero; contradiction
  let d := n/6
  have eq : n = 3*(2*d+1) := by dsimp [d]; omega
  have count : t+1 = 3*((2*d+1)*d) := by
    have kEq : k = 3*d+1 := by omega
    rw [eq,kEq] at budget
    nlinarith
  rw [shape,← Multiset.replicate_one (a := 3),← Multiset.replicate_add,count,eq]
  exact Bose.triangle_hamilton _ (by omega)

theorem odd_triangles_one_ham {n t : ℕ} (hn : 15 ≤ n) (ho : Odd n)
    {a : Multiset ℕ} (ha : IsAncestorList n a)
    (shape : a = Multiset.replicate t 3 + {3} + {n}) : Realizes n a :=
  odd_triangles_one_ham_of_total hn ho ha.total shape

end BHP
end

/- TriangleInduction -/
section
namespace BHP

abbrev triangleHamLengths (n t k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + {k} + {n}

private theorem baseAncestor {n t k} (hn : 15 ≤ n) (hk : 3 ≤ k ∧ k ≤ 5)
    (hb : (triangleHamLengths n t k).sum = edgeBudget n) :
    IsAncestorList n (triangleHamLengths n t k) := by
  have count (x : ℕ) : (triangleHamLengths n t k).count x =
      (if 3 = x then t else 0) + (if x = k then 1 else 0) + (if x = n then 1 else 0) := by
    simp only [triangleHamLengths,Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  have ns (x : ℕ) (hm : x ∈ triangleHamLengths n t k) : x = 3 ∨ x = k ∨ x = n := by
    simp only [triangleHamLengths,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with (h|h)|h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨fun x hm => ?_,hb,?_,?_,?_,?_,?_,?_⟩
  · rcases ns _ hm with h|h|h <;> omega
  · rw [show (triangleHamLengths n t k).filter (fun x => 6 ≤ x ∧ x < n) = 0 from
      Multiset.filter_eq_nil.mpr (fun x h => by have := ns x h; omega)]
    decide
  · rw [count,count]; split_ifs <;> omega
  · rw [count,count]; split_ifs <;> omega
  · rw [count,count,count]; split_ifs <;> omega
  · intro _ x hx hu
    rw [count]; split_ifs <;> omega
  · intro _ x hx hu
    rw [count]; split_ifs <;> omega

theorem triangles_one_ham_of_add_three {n : ℕ} (hn : 15 ≤ n)
    (h1 : AlspachHolds (n-1)) (h3 : AlspachHolds (n-3))
    (evenBase : Even n → ∀ t, (triangleHamLengths n t 3).sum = edgeBudget n → Realizes n (triangleHamLengths n t 3))
    (step : ∀ t k, 3 ≤ k → k+3 < n →
      Realizes n (triangleHamLengths n (t+1) k) → Realizes n (triangleHamLengths n t (k+3)))
    (k t : ℕ) (hk : 3 ≤ k) (hu : k < n) (hb : (triangleHamLengths n t k).sum = edgeBudget n) :
    Realizes n (triangleHamLengths n t k) := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases hs : k ≤ 5
    · have ha := baseAncestor hn ⟨hk,hs⟩ hb
      by_cases e : k = 3
      · subst k
        rcases Nat.even_or_odd n with he|ho
        · exact evenBase he t hb
        · exact odd_triangles_one_ham hn ho ha rfl
      · have hh : (triangleHamLengths n t k).count n = 1 := by
          simp [triangleHamLengths,Multiset.count_replicate,show 3 ≠ n by omega,
            show n ≠ k by omega]
        exact triangles_small_exception hn h1 h3 (by omega : k = 4 ∨ k = 5) ha hh rfl
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      apply step t j (by omega) hu
      apply ih j (by omega) _ (by omega) (by omega)
      simp only [triangleHamLengths,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,
        Multiset.sum_singleton] at hb ⊢
      omega

end BHP
end

/- AddThreeToK -/
section
namespace BHP
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem add_three_to_k {n : ℕ} (hn : 15 ≤ n) (t k : ℕ) (_hk : 3 ≤ k) (room : k+3 < n)
    (old : Realizes n (triangleHamLengths n (t+1) k)) : Realizes n (triangleHamLengths n t (k+3)) := by
  apply realizes_of_packing_transfer old
  intro P M hm full list
  obtain ⟨H,D,rfl,hH,lD⟩ := extract_cycle list
  obtain ⟨C,S,rfl,hC,lS⟩ := extract_cycle lD
  obtain ⟨Q,eQ,lQ⟩ := add_three_packing S C H t lS (by simpa using hH)
    (by simpa using hn) (by rw [hC,Fintype.card_fin]; omega) M hm
    (by simpa only [covered,cons_bind,add_left_comm] using full)
  refine ⟨Q,eQ,?_⟩
  change Q.map SimpleGraph.Cycle.length = _
  rw [lQ,hC,hH]
  simp only [triangleHamLengths,← singleton_add]
  ac_rfl

theorem triangles_one_ham_odd_or_nonzero_residue {n : ℕ} (hn : 15 ≤ n)
    (h1 : AlspachHolds (n-1)) (h3 : AlspachHolds (n-3))
    (k t : ℕ) (hk : 3 ≤ k) (hu : k < n) (hb : (triangleHamLengths n t k).sum = edgeBudget n)
    (caseOK : Odd n ∨ k % 3 ≠ 0) : Realizes n (triangleHamLengths n t k) := by
  apply triangles_one_ham_of_add_three hn h1 h3 _ (add_three_to_k hn) k t hk hu hb
  intro even i base
  exfalso
  rcases caseOK with odd|rem
  · exact (Nat.not_even_iff_odd.mpr odd) even
  · simp only [triangleHamLengths,sum_add,sum_replicate,smul_eq_mul,sum_singleton] at base hb
    omega

end BHP
end

/- SteinerLayers -/
section
namespace BHP.Steiner

structure Square (W : Type*) where
  row : W → W ≃ W
  comm (a b : W) : row a b = row b a

namespace Square
variable {W : Type*}

def rename (S : Square W) (f : W ≃ W) : Square W where
  row x := f.trans ((S.row (f x)).trans f.symm)
  comm x y := congrArg f.symm (S.comm (f x) (f y))

end Square

structure Diagonals (W J : Type*) (s : Fin 3 → Square W) where
  rise (i : Fin 3) (x : W) : (Fin 3 × W) ⊕ J
  extra (x : Fin 3 × W) (a : J) : (Fin 3 × W) ⊕ J
  extraExtra (a b : J) : (Fin 3 × W) ⊕ J

abbrev Pt (W J : Type*) := (Fin 3 × W) ⊕ J

namespace Diagonals

variable {W J : Type*} [DecidableEq W] (s : Fin 3 → Square W) (d : Diagonals W J s)

def riseThird (i : Fin 3) (a b : W) : Pt W J :=
  if (s i).row a a = b then d.rise i a else .inl (i,((s i).row a).symm b)

def third : Pt W J → Pt W J → Pt W J
  | .inl (i,a),.inl (j,b) =>
      if i = j then
        if a = b then .inl (i,a) else .inl (i+1,(s i).row a b)
      else if i+1 = j then d.riseThird s i a b else d.riseThird s j b a
  | .inl p,.inr a | .inr a,.inl p => d.extra p a
  | .inr a,.inr b => d.extraExtra a b

theorem same (i : Fin 3) (a b : W) :
    d.third s (.inl (i,a)) (.inl (i,b)) =
      if a = b then .inl (i,a) else .inl (i+1,(s i).row a b) := by simp [third]

theorem up (i : Fin 3) (a b : W) :
    d.third s (.inl (i,a)) (.inl (i+1,b)) = d.riseThird s i a b := by simp [third]

theorem down (i : Fin 3) (a b : W) :
    d.third s (.inl (i+1,b)) (.inl (i,a)) = d.riseThird s i a b := by
  have h : i+1+1 ≠ i := by fin_cases i <;> decide
  simp [third,h]

theorem symm (es : ∀ a b, d.extraExtra a b = d.extraExtra b a) (x y : Pt W J) :
    d.third s x y = d.third s y x := by
  rcases x with ⟨i,a⟩|a <;> rcases y with ⟨j,b⟩|b
  · rcases (by decide : ∀ i j : Fin 3, i=j ∨ i+1=j ∨ j+1=i) i j with rfl|rfl|e
    · by_cases h : a=b <;> simp [same,h,Ne.symm,(s i).comm]
    · rw [up,down]
    · rw [← e,down,up]
  · rfl
  · rfl
  · exact es _ _

theorem cancel (upDiag : ∀ i a, d.third s (.inl (i,a)) (d.rise i a) =
      .inl (i+1,(s i).row a a))
    (downDiag : ∀ i a, d.third s (.inl (i+1,(s i).row a a)) (d.rise i a) = .inl (i,a))
    (ex : ∀ p b, d.third s (.inl p) (d.extra p b) = .inr b)
    (ex' : ∀ p b, d.third s (.inr b) (d.extra p b) = .inl p)
    (ex₂ : ∀ a b, d.third s (.inr a) (d.extraExtra a b) = .inr b)
    (x y : Pt W J) : d.third s x (d.third s x y) = y := by
  rcases x with ⟨i,a⟩|a <;> rcases y with ⟨j,b⟩|b
  · rcases (by decide : ∀ i j : Fin 3, i=j ∨ i+1=j ∨ j+1=i) i j with rfl|rfl|e
    · rw [same]
      split_ifs with h
      · subst b; simp [same]
      · rw [up,riseThird,if_neg (fun eq => h (((s i).row a).injective eq)),Equiv.symm_apply_apply]
    · rw [up,riseThird]
      split_ifs with h
      · rw [upDiag,h]
      · rw [same,if_neg (fun eq => h ((congrArg ((s i).row a) eq).trans (Equiv.apply_symm_apply ..))),Equiv.apply_symm_apply]
    · subst i
      rw [down,riseThird]
      split_ifs with h
      · rw [← h,downDiag]
      · let z := ((s j).row b).symm a
        have bz : b ≠ z := fun eq => h ((congrArg ((s j).row b) eq).trans (Equiv.apply_symm_apply ..))
        have val : (s j).row z b = a := ((s j).comm ..).trans (Equiv.apply_symm_apply ..)
        rw [down,riseThird,if_neg (fun eq => bz (((s j).row z).injective (eq.trans val.symm)).symm)]
        exact congrArg (fun p => Sum.inl (j,p)) (((s j).row z).symm_apply_eq.mpr val.symm)
  · exact ex _ _
  · exact ex' _ _
  · exact ex₂ _ _

end Diagonals
end BHP.Steiner
end

/- BoseLayerSquare -/
section
namespace BHP.Steiner.BoseEven

abbrev W (d : ℕ) := Fin (2*d+1)

private theorem double_inj (d : ℕ) : Function.Injective (fun x : W d => x+x) := by
  intro x y h
  have h' := congrArg Fin.val h
  simp only [Fin.val_add] at h'
  have normalize (a : W d) : (a.val+a.val) % (2*d+1) =
      if a.val+a.val < 2*d+1 then a.val+a.val else a.val+a.val-(2*d+1) := by
    have := a.isLt
    split_ifs with hl
    · exact Nat.mod_eq_of_lt hl
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [normalize,normalize] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

noncomputable def dbl (d : ℕ) : W d ≃ W d :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (double_inj d))

noncomputable def square (d : ℕ) : Square (W d) where
  row x := (Equiv.addLeft x).trans (dbl d).symm
  comm x y := congrArg (dbl d).symm (add_comm x y)

theorem val {d} (x y : W d) : (square d).row x y = (dbl d).symm (x+y) := rfl
@[simp] theorem diag {d} (x : W d) : (square d).row x x = x := (dbl d).symm_apply_apply x
@[simp] theorem half_zero (d) : (dbl d).symm 0 = 0 := (dbl d).symm_apply_eq.mpr (zero_add _).symm

theorem neg_ne {d} (x : W d) (nz : x ≠ 0) : -x ≠ x := by
  intro h
  apply nz
  apply double_inj d
  change x+x = 0+0
  calc
    x+x = x+(-x) := congrArg (x+·) h.symm
    _ = 0+0 := by simp

end BHP.Steiner.BoseEven
end

/- SteinerRestriction -/
section
namespace BHP.Steiner
open SimpleGraph AlspachConjecture

structure System (U : Type*) where
  third : U → U → U
  symm (x y) : third x y = third y x
  cancel (x y) : third x (third x y) = y
  idem (x) : third x x = x

theorem System.apart {U} (S : System U) {x y} (hne : x ≠ y) :
    S.third x y ≠ x ∧ S.third x y ≠ y := by
  have left {a b} (h : a ≠ b) : S.third a b ≠ a := by
    intro eq
    have q := S.cancel a b
    rw [eq,S.idem] at q
    exact h q
  exact ⟨left hne,S.symm x y ▸ left hne.symm⟩

private noncomputable def blockOrder {V : Type*} [Fintype V] (t : Finset V) (h : t.card = 3) :
    Fin 3 ≃ t := Fintype.equivOfCardEq (by simpa using h.symm)

private noncomputable def blockCycle {V : Type*} [Fintype V] (t : Finset V) (h : t.card = 3) :
    Cycle (completeGraph V) :=
  let f := (blockOrder t h).toEmbedding.trans (Function.Embedding.subtype _)
  liftCycle ⟨f,fun e => f.injective.ne e⟩ f.injective triangle

private theorem block_edges {V : Type*} [Fintype V] (t : Finset V) (h : t.card = 3) (x y : V) :
    s(x,y) ∈ (blockCycle t h).edges ↔ x ≠ y ∧ x ∈ t ∧ y ∈ t := by
  classical
  let f (i : Fin 3) : V := (blockOrder t h i).val
  have inj : Function.Injective f := Subtype.val_injective.comp (blockOrder t h).injective
  have mem (i) : f i ∈ t := (blockOrder t h i).property
  have edge : (blockCycle t h).edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 0)] := rfl
  rw [edge]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Sym2.eq_iff]
  constructor
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;>
      exact ⟨inj.ne (by decide),mem _,mem _⟩
  · rintro ⟨hne,hx,hy⟩
    obtain ⟨i,hi⟩ := (blockOrder t h).surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := (blockOrder t h).surjective ⟨y,hy⟩
    have hi' : f i = x := congrArg Subtype.val hi
    have hj' : f j = y := congrArg Subtype.val hj
    subst x; subst y
    fin_cases i <;> fin_cases j <;> tauto

theorem restrict_system {U V : Type*} [Fintype V] (S : System U) (g : V ↪ U) :
    ∃ T : Multiset (Cycle (completeGraph V)), (∀ C ∈ T, C.length = 3) ∧
      ∀ x y, coverage T s(x,y) =
        (open Classical in if x ≠ y ∧ S.third (g x) (g y) ∈ Set.range g then 1 else 0) := by
  classical
  let Block (t : Finset V) := t.card = 3 ∧
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∃ z ∈ t, g z = S.third (g x) (g y)
  let I := {t : Finset V // Block t}
  let tri (i : I) := blockCycle i.val i.property.1
  refine ⟨indexedFamily tri,?_,?_⟩
  · intro C h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    rfl
  · intro x y
    rw [coverage_indexed]
    by_cases h : x ≠ y ∧ S.third (g x) (g y) ∈ Set.range g
    · rw [if_pos h,Finset.card_eq_one]
      obtain ⟨z,hz⟩ := h.2
      have dif := S.apart (g.injective.ne h.1)
      have zx : z ≠ x := fun eq => dif.1 (hz.symm.trans (congrArg g eq))
      have zy : z ≠ y := fun eq => dif.2 (hz.symm.trans (congrArg g eq))
      let t : Finset V := {x,y,z}
      have card : t.card = 3 := by simp [t,h.1,zx.symm,zy.symm]
      have rel : Block t := by
        refine ⟨card,?_⟩
        have ax : S.third (g x) (g z) = g y := hz ▸ S.cancel _ _
        have ay : S.third (g y) (g z) = g x := by rw [hz,S.symm (g x),S.cancel]
        intro u hu v hv huv
        simp only [t,Finset.mem_insert,Finset.mem_singleton] at hu hv ⊢
        have h₁ := (S.symm (g x) (g y)).symm
        have h₂ := (S.symm (g x) (g z)).symm
        have h₃ := (S.symm (g y) (g z)).symm
        grind
      let i : I := ⟨t,rel⟩
      refine ⟨i,Finset.ext (fun j => ?_)⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      change s(x,y) ∈ (blockCycle j.val j.property.1).edges ↔ j = i
      rw [block_edges]
      constructor
      · rintro ⟨_,hx,hy⟩
        obtain ⟨w,hw,he⟩ := j.property.2 x hx y hy h.1
        have wz := g.injective (he.trans hz.symm)
        apply Subtype.ext
        symm
        apply Finset.eq_of_subset_of_card_le (s := t) (t := j.val)
        · simp only [t,Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨hx,hy,wz ▸ hw⟩
        · rw [card,j.property.1]
      · rintro rfl
        exact ⟨h.1,by simp [i,t],by simp [i,t]⟩
    · rw [if_neg h,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro j _
      change s(x,y) ∉ (blockCycle j.val j.property.1).edges
      rw [block_edges]
      rintro ⟨hne,hx,hy⟩
      obtain ⟨w,_,he⟩ := j.property.2 x hx y hy hne
      exact h ⟨hne,w,he⟩

end BHP.Steiner
end

/- SteinerCompletions -/
section
namespace BHP.Steiner

def boseDiag {W : Type*} (s : Fin 3 → Square W) : Diagonals W Empty s where
  rise i x := .inl (i+2,x)
  extra _ := Empty.elim
  extraExtra := Empty.elim

def boseSystem {W : Type*} [DecidableEq W] (s : Fin 3 → Square W)
    (diag : ∀ i x, (s i).row x x = x) : System (Pt W Empty) where
  third := (boseDiag s).third s
  symm := (boseDiag s).symm s (fun a => a.elim)
  idem := by rintro (⟨i,x⟩|a); exact (boseDiag s).same s i x x |>.trans (if_pos rfl); exact a.elim
  cancel := by
    apply (boseDiag s).cancel s
    · intro i x; fin_cases i <;> simp [Diagonals.third,Diagonals.riseThird,boseDiag,diag]
    · intro i x; fin_cases i <;> simp [Diagonals.third,Diagonals.riseThird,boseDiag,diag]
    · exact fun _ a => a.elim
    · exact fun _ a => a.elim
    · exact fun a => a.elim

def skolemDiag {L : Type*} (s : Fin 3 → Square (L × Bool)) (h : Fin 3 → L ≃ L) :
    Diagonals (L × Bool) Unit s where
  rise i x := if x.2 then .inr () else .inl (i+2,x)
  extra p _ := if p.2.2 then .inl (p.1+1,(h p.1 p.2.1,false)) else
    .inl (p.1+2,((h (p.1+2)).symm p.2.1,true))
  extraExtra _ _ := .inr ()

def skolemSystem {L : Type*} [DecidableEq L] (s : Fin 3 → Square (L × Bool))
    (h : Fin 3 → L ≃ L)
    (diag : ∀ i x b, (s i).row (x,b) (x,b) = (if b then h i x else x,false)) :
    System (Pt (L × Bool) Unit) where
  third := (skolemDiag s h).third s
  symm := (skolemDiag s h).symm s (by intro _ _; rfl)
  idem := by rintro (⟨i,x⟩|⟨⟩); exact ((skolemDiag s h).same s i x x).trans (if_pos rfl); rfl
  cancel := by
    apply (skolemDiag s h).cancel s
    · rintro i ⟨x,b⟩; cases b <;> fin_cases i <;>
        simp [Diagonals.third,Diagonals.riseThird,skolemDiag,diag]
    · rintro i ⟨x,b⟩; cases b <;> fin_cases i <;>
        simp [Diagonals.third,Diagonals.riseThird,skolemDiag,diag]
    · rintro ⟨i,x,b⟩ ⟨⟩; cases b <;> fin_cases i <;>
        simp [Diagonals.third,Diagonals.riseThird,skolemDiag,diag]
    · rintro ⟨i,x,b⟩ ⟨⟩; cases b <;> fin_cases i <;>
        simp [Diagonals.third,skolemDiag]
    · rintro ⟨⟩ ⟨⟩; rfl

end BHP.Steiner
end

/- TwoMatchHamilton -/
section
namespace BHP.Steiner
open SimpleGraph

def Joined {V : Type*} (f g : V → V) := ∀ (P : V → Prop), (∃ x, P x) →
  (∀ x, P x → P (f x) ∧ P (g x)) → ∀ x, P x

theorem hamilton_of_partners {V : Type*} [Fintype V] [Nonempty V] (f g : V → V)
    (fi : Function.Involutive f) (gi : Function.Involutive g)
    (ff : ∀ x, f x ≠ x) (gf : ∀ x, g x ≠ x) (distinct : ∀ x, f x ≠ g x)
    (joined : Joined f g) :
    ∃ H : Cycle (completeGraph V), H.length = Fintype.card V ∧
      ∀ x y, s(x,y) ∈ H.edges ↔ f x = y ∨ g x = y := by
  classical
  let G : SimpleGraph V := {
    Adj x y := f x = y ∨ g x = y
    symm := ⟨by rintro x _ (rfl|rfl); exact .inl (fi x); exact .inr (gi x)⟩
    loopless := ⟨fun x h => h.elim (ff _) (gf _)⟩ }
  have near (x) : G.neighborSet x = {f x,g x} := by ext y; simp [G,eq_comm]
  have cyc : G.IsCycles := by
    intro x _
    rw [near,Set.ncard_pair (distinct _)]
  let v : V := Classical.ofNonempty
  let c := G.connectedComponentMk v
  have all (x : V) : x ∈ c.supp := by
    apply joined (fun x => x ∈ c.supp) (⟨v,rfl⟩ : ∃ x, x ∈ c.supp) _ x
    intro z hz
    exact ⟨(c.mem_supp_congr_adj (show G.Adj z (f z) from .inl rfl)).mp hz,
      (c.mem_supp_congr_adj (show G.Adj z (g z) from .inr rfl)).mp hz⟩
  obtain ⟨p,hp,supp⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (all v) (⟨f v,Or.inl rfl⟩ : (G.neighborSet v).Nonempty)
  have every (x) : x ∈ p.toSubgraph.verts := supp ▸ all x
  have adj (x y) := hp.adj_toSubgraph_iff_of_isCycles cyc (every x) y
  let C : Cycle G := ⟨v,p,hp⟩
  let lift : G →g completeGraph V := ⟨id,fun h => h.ne⟩
  refine ⟨liftCycle lift Function.injective_id C,?_,?_⟩
  · have verts : p.support.tail.toFinset = Finset.univ := by
      ext x
      simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
      have h := (Walk.mem_verts_toSubgraph _).mp (every x)
      rcases (p.mem_support_iff.mp h) with rfl|t
      · exact p.end_mem_tail_support hp.not_nil
      · exact t
    have e := congrArg Finset.card verts
    rw [List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,p.length_support,
      Finset.card_univ] at e
    exact (Walk.length_map ..).trans (by change p.length = _; omega)
  · intro x y
    change s(x,y) ∈ (p.map lift).edges ↔ _
    rw [Walk.edges_map]
    have ident : Sym2.map (⇑lift) = id := by ext a; induction a using Sym2.ind with | h a b => rfl
    rw [ident,List.map_id,← Walk.adj_toSubgraph_iff_mem_edges]
    exact adj x y

end BHP.Steiner
end

/- DeletedTriple -/
section
namespace BHP.Steiner
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

structure Deleted (U V : Type*) where
  S : System U
  g : V ↪ U
  hole : Fin 3 ↪ U
  apart (i x) : hole i ≠ g x
  full (u) : u ∈ Set.range g ∨ u ∈ Set.range hole
  block (i j) : S.third (hole i) (hole j) ∈ Set.range hole

namespace Deleted
variable {U V : Type*} (D : Deleted U V)

theorem exists_mate (i : Fin 3) (x : V) : D.S.third (D.hole i) (D.g x) ∈ Set.range D.g := by
  rcases D.full (D.S.third (D.hole i) (D.g x)) with h|⟨j,eq⟩
  · exact h
  · have h := D.S.cancel (D.hole i) (D.g x)
    rw [← eq] at h
    obtain ⟨k,hk⟩ := D.block i j
    exact (D.apart k x (hk.trans h)).elim

noncomputable def mate (i : Fin 3) (x : V) := (D.exists_mate i x).choose
theorem apply_mate (i : Fin 3) (x : V) : D.g (D.mate i x) = D.S.third (D.hole i) (D.g x) :=
  (D.exists_mate i x).choose_spec

theorem invol (i) : Function.Involutive (D.mate i) := by
  intro x; apply D.g.injective; rw [D.apply_mate,D.apply_mate,D.S.cancel]

theorem free (i x) : D.mate i x ≠ x := by
  intro h
  exact (D.S.apart (D.apart i x)).2 ((D.apply_mate i x).symm.trans (congrArg D.g h))

theorem mate_iff (i x y) : D.mate i x = y ↔ D.S.third (D.g x) (D.g y) = D.hole i := by
  rw [← D.g.injective.eq_iff,D.apply_mate,D.S.symm (D.hole i)]
  constructor <;> intro h
  · rw [← h,D.S.cancel]
  · rw [← h,D.S.cancel]

theorem different {i j} (h : i ≠ j) (x) : D.mate i x ≠ D.mate j x := by
  intro eq
  apply h
  exact D.hole.injective (((D.mate_iff _ _ _).mp eq).symm.trans ((D.mate_iff _ _ _).mp rfl))

theorem triangles_off_two [Fintype V] [Nonempty V] (connected : Joined (D.mate 0) (D.mate 1)) :
    ∃ (H : Cycle (completeGraph V)) (T : Multiset (Cycle (completeGraph V))),
      H.length = Fintype.card V ∧ (∀ C ∈ T, C.length = 3) ∧
      ∀ x y, coverage (H ::ₘ T) s(x,y) = (open Classical in if x ≠ y ∧ D.mate 2 x ≠ y then 1 else 0) := by
  classical
  obtain ⟨H,hl,hE⟩ := hamilton_of_partners (D.mate 0) (D.mate 1) (D.invol 0) (D.invol 1)
    (D.free 0) (D.free 1) (D.different (by decide)) connected
  obtain ⟨T,hT,ht⟩ := restrict_system D.S D.g
  refine ⟨H,T,hl,hT,?_⟩
  intro x y
  have outside : D.S.third (D.g x) (D.g y) ∈ Set.range D.g ↔
      ∀ i, D.mate i x ≠ y := by
    constructor
    · rintro ⟨z,hz⟩ i e
      exact D.apart i z (((D.mate_iff _ _ _).mp e).symm.trans hz.symm)
    · intro h
      rcases D.full (D.S.third (D.g x) (D.g y)) with hr|⟨i,eq⟩
      · exact hr
      · exact (h i ((D.mate_iff _ _ _).mpr eq.symm)).elim
  rw [coverage_cons,ht]
  simp only [hE,outside]
  have m0 := D.free 0 x
  have m1 := D.free 1 x
  have m02 := D.different (i := 0) (j := 2) (by decide) x
  have m12 := D.different (i := 1) (j := 2) (by decide) x
  have all : (∀ i, D.mate i x ≠ y) ↔ D.mate 0 x ≠ y ∧ D.mate 1 x ≠ y ∧ D.mate 2 x ≠ y :=
    ⟨fun h => ⟨h _,h _,h _⟩,by rintro ⟨a,b,c⟩ i; fin_cases i <;> assumption⟩
  simp only [all]
  split_ifs <;> grind

end Deleted
end BHP.Steiner
end

/- LayerHole -/
section
namespace BHP.Steiner

abbrev Nonzero {W : Type*} (z : W) := {x : W // x ≠ z}

def includeLayers {W J : Type*} (z : W) : Pt (Nonzero z) J ↪ Pt W J :=
  Function.Embedding.sumMap ((Function.Embedding.refl (Fin 3)).prodMap (Function.Embedding.subtype _))
    (Function.Embedding.refl J)

def zeroLayer {W J : Type*} (z : W) : Fin 3 ↪ Pt W J :=
  ⟨fun i => .inl (i,z),fun _ _ e => congrArg Prod.fst (Sum.inl.inj e)⟩

def holeLayers {W J : Type*} (z : W) (S : System (Pt W J))
    (block : ∀ i j, S.third (.inl (i,z)) (.inl (j,z)) ∈ Set.range (zeroLayer (J := J) z)) :
    Deleted (Pt W J) (Pt (Nonzero z) J) where
  S := S
  g := includeLayers z
  hole := zeroLayer z
  apart := by
    rintro i (⟨k,x⟩|u) eq
    · exact x.property ((congrArg Prod.snd (Sum.inl.inj eq)).symm)
    · contradiction
  full := by
    rintro (⟨k,x⟩|y)
    · by_cases e : x = z
      · exact .inr ⟨k,e ▸ rfl⟩
      · exact .inl ⟨.inl (k,⟨x,e⟩),rfl⟩
    · exact .inl ⟨.inr y,rfl⟩
  block := block

def restrictPerm {W : Type*} {z : W} (p : W ≃ W) (pz : p z = z) : Nonzero z ≃ Nonzero z where
  toFun x := ⟨p x,fun e => x.property (p.injective (e.trans pz.symm))⟩
  invFun x := ⟨p.symm x,fun e => x.property (p.symm_apply_eq.mp e |>.trans pz)⟩
  left_inv x := Subtype.ext (p.symm_apply_apply x)
  right_inv x := Subtype.ext (p.apply_symm_apply x)

noncomputable def extendPerm {W : Type*} {z : W} (p : Nonzero z ≃ Nonzero z) : W ≃ W := by
  classical
  let f (q : Nonzero z ≃ Nonzero z) (x : W) := if h : x = z then z else (q ⟨x,h⟩).val
  refine ⟨f p,f p.symm,?_,?_⟩
  · intro x; by_cases h : x = z
    · simp [f,h]
    · simp [f,h,(p ⟨x,h⟩).property]
  · intro x; by_cases h : x = z
    · simp [f,h]
    · simp [f,h,(p.symm ⟨x,h⟩).property]

@[simp] theorem extendPerm_zero {W} {z : W} (p : Nonzero z ≃ Nonzero z) : extendPerm p z = z := by
  classical
  simp [extendPerm]

@[simp] theorem extendPerm_other {W} {z : W} (p : Nonzero z ≃ Nonzero z) (x : Nonzero z) :
    extendPerm p x.val = (p x).val := by classical simp [extendPerm,x.property]

theorem mate_of_third {U V : Type*} (D : Deleted U V) (i : Fin 3) (x y : V)
    (eq : D.S.third (D.hole i) (D.g x) = D.g y) : D.mate i x = y :=
  D.g.injective ((D.apply_mate _ _).trans eq)

end BHP.Steiner
end

/- PartnerOrbit -/
section
namespace BHP.Steiner

def Orbit {V : Type*} (f g : V → V) (a b : V) : Prop :=
  ∀ P : V → Prop, P a → (∀ x, P x → P (f x) ∧ P (g x)) → P b

namespace Orbit
variable {V : Type*} {f g : V → V} {x y z : V}

protected theorem refl (x : V) : Orbit f g x x := fun _ h _ => h

theorem trans (a : Orbit f g x y) (b : Orbit f g y z) : Orbit f g x z :=
  fun p h step => b p (a p h step) step

theorem left (x) : Orbit f g x (f x) := fun _ h step => (step x h).1
theorem right (x) : Orbit f g x (g x) := fun _ h step => (step x h).2

theorem symm (fi : Function.Involutive f) (gi : Function.Involutive g)
    (h : Orbit f g x y) : Orbit f g y x := by
  apply h (fun z => Orbit f g z x) (.refl _) _
  intro z hz
  have l := left (g := g) (f := f) (f z)
  have r := right (f := f) (g := g) (g z)
  rw [fi] at l
  rw [gi] at r
  exact ⟨l.trans hz,r.trans hz⟩

end Orbit

theorem even_of_mates {V : Type*} [Fintype V] (f : V → V) (fi : Function.Involutive f)
    (ff : ∀ x, f x ≠ x) (s : Finset V) (closed : ∀ x ∈ s, f x ∈ s) : Even s.card := by
  classical
  let m (x : s) : s := ⟨f x,closed x x.property⟩
  let M : (SimpleGraph.completeGraph s).Subgraph := {
    verts := Set.univ
    Adj x y := m x = y
    adj_sub := fun {x y} h ne => ff x (congrArg Subtype.val (h.trans ne.symm))
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨by rintro x _ rfl; exact Subtype.ext (fi _)⟩ }
  have perfect : M.IsPerfectMatching := SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    (fun x => ⟨m x,rfl,fun _ h => Eq.symm h⟩)
  simpa using perfect.even_card

end BHP.Steiner
end

/- AlternatingPartners -/
section
namespace BHP.Steiner

theorem join_bipartite_matching {V : Type*} [Fintype V] [Nonempty V] (f : V → V)
    (fi : Function.Involutive f) (ff : ∀ x, f x ≠ x) (color : V → Bool)
    (g₀ : V → V) (invol : Function.Involutive g₀) (opposite : ∀ x, color (g₀ x) = !color x) :
    ∃ g : V → V, Function.Involutive g ∧ (∀ x, color (g x) = !color x) ∧ Joined f g := by
  classical
  let s : V := Classical.ofNonempty
  let reach (g : V → V) := Finset.univ.filter (Orbit f g s)
  let options := Finset.univ.filter (fun g : V → V =>
    Function.Involutive g ∧ ∀ x, color (g x) = !color x)
  obtain ⟨g,good,best⟩ := options.exists_max_image (fun g => (reach g).card)
    ⟨g₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,invol,opposite⟩⟩
  obtain ⟨gi,gc⟩ := (Finset.mem_filter.mp good).2
  have gf (x) : g x ≠ x := by intro h; have := gc x; rw [h] at this; cases z : color x <;> simp [z] at this
  have all (x) : Orbit f g s x := by
    by_contra no
    have pick : ∃ y, ¬ Orbit f g s y ∧ color y = color s := by
      by_cases h : color x = color s
      · exact ⟨x,no,h⟩
      · exact ⟨g x,fun yes => no (gi x ▸ yes.trans (Orbit.right _)),by rw [gc]; cases a : color x <;> cases b : color s <;> simp_all⟩
    obtain ⟨y,yn,yc⟩ := pick
    have sr : Orbit f g s s := .refl _
    have sgr := Orbit.right (f := f) (g := g) s
    have ngy : ¬ Orbit f g s (g y) := fun yes => yn (gi y ▸ yes.trans (Orbit.right _))
    have sy : s ≠ y := fun eq => yn (eq ▸ sr)
    have sg : s ≠ g y := fun eq => ngy (eq ▸ sr)
    have yg : y ≠ g s := fun eq => yn (eq ▸ sgr)
    let t := Equiv.swap s y
    let k (v) := t (g (t v))
    have ti (z) : t (t z) = z := Equiv.swap_apply_self .. 
    have ki : Function.Involutive k := by intro v; simp only [k,ti]; rw [gi,ti]
    have keepColor (z) : color (t z) = color z := by
      by_cases a : z = s <;> by_cases b : z = y <;> simp_all [t,Equiv.swap_apply_def]
    have kc (z) : color (k z) = !color z := by simp only [k,keepColor,gc]
    have ks : k s = g y := by simp [k,t,Equiv.swap_apply_of_ne_of_ne sg.symm (gf y)]
    have ky : k y = g s := by simp [k,t,Equiv.swap_apply_of_ne_of_ne (gf s) yg.symm]
    have regular (z) (a : z ≠ s) (b : z ≠ y) (c : z ≠ g s) (d : z ≠ g y) : k z = g z := by
      have e : g z ≠ s := fun h => c ((gi z).symm.trans (congrArg g h))
      have e' : g z ≠ y := fun h => d ((gi z).symm.trans (congrArg g h))
      simp only [k,t,Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne e e']
    let T := reach g ∩ reach k
    have inT (z) : z ∈ T ↔ Orbit f g s z ∧ Orbit f k s z := by simp [T,reach]
    have sT := (inT s).mpr ⟨sr,.refl _⟩
    have toGs : Orbit f k s (g s) := by
      by_contra gs
      have closedF (z) (hz : z ∈ T) : f z ∈ T := (inT _).mpr
        ⟨((inT _).mp hz).1.trans (Orbit.left _),((inT _).mp hz).2.trans (Orbit.left _)⟩
      have evenT := even_of_mates f fi ff T closedF
      have closedG (z) (hz : z ∈ T.erase s) : g z ∈ T.erase s := by
        obtain ⟨nz,mz⟩ := Finset.mem_erase.mp hz
        obtain ⟨old,new⟩ := (inT _).mp mz
        have a : z ≠ y := fun h => yn (h ▸ old)
        have b : z ≠ g s := fun h => gs (h ▸ new)
        have c : z ≠ g y := fun h => ngy (h ▸ old)
        exact Finset.mem_erase.mpr ⟨fun h => b ((gi z).symm.trans (congrArg g h)),
          (inT _).mpr ⟨old.trans (Orbit.right _),regular z nz a b c ▸ new.trans (Orbit.right _)⟩⟩
      have evenE := even_of_mates g gi gf _ closedG
      rw [Finset.card_erase_of_mem sT] at evenE
      have pos := Finset.card_pos.mpr ⟨s,sT⟩
      obtain ⟨i,hi⟩ := evenT
      obtain ⟨j,hj⟩ := evenE
      omega
    have toY : Orbit f k s y := by
      have h := ki y
      rw [ky] at h
      exact h ▸ toGs.trans (Orbit.right _)
    have toGy : Orbit f k s (g y) := ks ▸ Orbit.right (f := f) (g := k) s
    have lift (z) (h : Orbit f g s z) : Orbit f k s z := by
      apply h (Orbit f k s) (.refl _) _
      intro w hw
      refine ⟨hw.trans (Orbit.left _),?_⟩
      by_cases a : w=s
      · exact a ▸ toGs
      by_cases b : w=y
      · exact b ▸ toGy
      by_cases c : w=g s
      · rw [c,gi]; exact .refl _
      by_cases d : w=g y
      · rw [d,gi]; exact toY
      exact regular w a b c d ▸ hw.trans (Orbit.right _)
    have strict : reach g ⊂ reach k := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_,fun eq => ?_⟩
      · simp only [reach,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
        exact lift _ hz
      · exact yn (by have hy : y ∈ reach k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,toY⟩
                     rw [← eq] at hy; exact (Finset.mem_filter.mp hy).2)
    exact (not_lt_of_ge (best k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,kc⟩))) (Finset.card_lt_card strict)
  refine ⟨g,gi,gc,?_⟩
  rintro p ⟨x,hx⟩ closed y
  exact ((all x).symm fi gi |>.trans (all y)) p hx closed

end BHP.Steiner
end

/- ColumnHamilton -/
section
namespace BHP.Steiner

theorem join_columns {K V : Type*} (l m r : K → V) (old new : V → V)
    (oi : Function.Involutive old) (ni : Function.Involutive new)
    (cover : ∀ v, ∃ k, v = l k ∨ v = m k ∨ v = r k)
    (lm : ∀ k, l k = m k ∨ old (l k) = m k)
    (mr : ∀ k, m k = r k ∨ new (m k) = r k)
    (a b : K → K) (la : ∀ k, new (l k) = l (a k)) (rb : ∀ k, old (r k) = r (b k))
    (joined : Joined a b) : Joined old new := by
  intro P nonempty closed
  have old_iff (x) : P (old x) ↔ P x := ⟨fun h => oi x ▸ (closed _ h).1,fun h => (closed _ h).1⟩
  have new_iff (x) : P (new x) ↔ P x := ⟨fun h => ni x ▸ (closed _ h).2,fun h => (closed _ h).2⟩
  have lm' (k) : P (l k) ↔ P (m k) := by rcases lm k with e|e; rw [e]; rw [← e,old_iff]
  have mr' (k) : P (m k) ↔ P (r k) := by rcases mr k with e|e; rw [e]; rw [← e,new_iff]
  have lr (k) := (lm' k).trans (mr' k)
  have first : ∃ k, P (l k) := by
    obtain ⟨v,hv⟩ := nonempty
    obtain ⟨k,rfl|rfl|rfl⟩ := cover v
    · exact ⟨k,hv⟩
    · exact ⟨k,(lm' _).mpr hv⟩
    · exact ⟨k,(lr _).mpr hv⟩
  have all := joined (fun k => P (l k)) first (by
    intro k h
    refine ⟨la k ▸ (closed _ h).2,(lr _).mpr ?_⟩
    exact rb k ▸ (closed _ ((lr _).mp h)).1)
  intro v
  obtain ⟨k,rfl|rfl|rfl⟩ := cover v
  · exact all _
  · exact (lm' _).mp (all _)
  · exact (lr _).mp (all _)

theorem conjugate_bipartite {V : Type*} (g b : V → V) (gi : Function.Involutive g)
    (bi : Function.Involutive b) (color : V → Bool)
    (gc : ∀ x, color (g x) = !color x) (bc : ∀ x, color (b x) = !color x) :
    ∃ p : V ≃ V, (∀ x, color x = false → p x = x) ∧
      (∀ x, color (p x) = color x) ∧ ∀ x, p (b x) = g (p x) := by
  change ∀ x, g (g x) = x at gi
  change ∀ x, b (b x) = x at bi
  let f (x) := if color x then g (b x) else x
  let k (x) := if color x then b (g x) else x
  have fc (x) : color (f x) = color x := by cases h : color x <;> simp [f,h,gc,bc]
  have kc (x) : color (k x) = color x := by cases h : color x <;> simp [k,h,gc,bc]
  let p : V ≃ V := {
    toFun := f
    invFun := k
    left_inv := by intro x; change (if color (f x) then b (g (f x)) else f x) = x
                   rw [fc]; cases h : color x <;> simp [f,h,gi,bi]
    right_inv := by intro x; change (if color (k x) then g (b (k x)) else k x) = x
                    rw [kc]; cases h : color x <;> simp [k,h,gi,bi] }
  refine ⟨p,fun x hx => by change f x = x; simp [f,hx],fc,?_⟩
  intro x
  change f (b x) = g (f x)
  cases h : color x <;> simp [f,bc,h,bi,gi]

end BHP.Steiner
end

/- TriangleMatchingReadout -/
section
namespace BHP.Steiner
open SimpleGraph AlspachConjecture Multiset OMA.AlspachSwitch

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

theorem realize_triangles_matching {V : Type*} [Fintype V] {n t : ℕ}
    (he : Even n) (card : Fintype.card V = n) (m : V → V) (mi : Function.Involutive m)
    (mf : ∀ x, m x ≠ x) (H : Cycle (completeGraph V)) (T : Family V)
    (hl : H.length = n) (tri : ∀ C ∈ T, C.length = 3)
    (cover : ∀ x y, coverage (H ::ₘ T) s(x,y) =
      (open Classical in if x ≠ y ∧ m x ≠ y then 1 else 0))
    (sum : (triangleHamLengths n t 3).sum = edgeBudget n) : Realizes n (triangleHamLengths n t 3) := by
  classical
  let M := matchingFrom m mi mf
  have degree (x) : M.spanningCoe.degree x = 1 := by
    have eq : M.spanningCoe.neighborFinset x = {m x} := by
      ext z; simp only [mem_neighborFinset,Finset.mem_singleton]; exact eq_comm
    rw [← card_neighborFinset_eq_degree,eq,Finset.card_singleton]
  have size := M.spanningCoe.sum_degrees_eq_twice_card_edges
  simp only [degree,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,card] at size
  have full : covered (H ::ₘ T) + M.spanningCoe.edgeFinset.val = allEdges V := by
    apply Multiset.ext.mpr; intro e; induction e using Sym2.ind with
    | h x y =>
      rw [count_add,count_covered_eq_coverage,cover,full_count]
      have cmp : s(x,y) ∈ M.spanningCoe.edgeFinset.val ↔ m x = y := mem_edgeFinset
      by_cases h : m x = y
      · have ne : x ≠ y := fun e => mf x (h.trans e.symm)
        rw [nodup_iff_count_eq_one.mp M.spanningCoe.edgeFinset.nodup _ (cmp.mpr h)]
        simp [h,ne]
      · rw [count_eq_zero_of_notMem (mt cmp.mp h)]
        by_cases e : x = y <;> simp [e,h]
  have lT : lengths T = replicate T.card 3 := by
    change T.map SimpleGraph.Cycle.length = _
    calc
      _ = T.map (fun _ => 3) := map_congr rfl tri
      _ = _ := map_const' ..
  have cLen (P : Family V) : (covered P).card = (lengths P).sum := by
    induction P using Multiset.induction_on with
    | empty => rfl
    | cons c P ih =>
      rw [show covered (c ::ₘ P) = (c.edges : Multiset _) + covered P from cons_bind ..,
        show lengths (c ::ₘ P) = c.length ::ₘ lengths P from map_cons ..]
      rw [card_add,ih,sum_cons,coe_card]; exact congrArg (· + _) c.walk.length_edges
  have total := congrArg Multiset.card full
  change (covered (H ::ₘ T) + M.spanningCoe.edgeFinset.val).card = (completeGraph V).edgeFinset.card at total
  rw [card_add,cLen,show lengths (H ::ₘ T) = H.length ::ₘ lengths T from map_cons ..,
    sum_cons,lT,sum_replicate,smul_eq_mul,hl,card_edgeFinset_top_eq_card_choose_two,card] at total
  simp only [triangleHamLengths,sum_add,sum_replicate,smul_eq_mul,sum_singleton,edgeBudget,
    if_neg (Nat.not_odd_iff_even.mpr he)] at sum
  have count : T.card = t+1 := by change _ + M.spanningCoe.edgeFinset.card = _ at total; omega
  let e : V ≃ Fin n := Fintype.equivOfCardEq (by simpa using card)
  let m' (x) := e (m (e.symm x))
  have inv' : Function.Involutive m' := by intro x; simp [m',mi (e.symm x)]
  have free' (x) : m' x ≠ x := fun eq => mf (e.symm x) (by simpa [m'] using congrArg e.symm eq)
  let I := matchingFrom m' inv' free'
  obtain ⟨r,hr⟩ := matching_coordinates I (matchingFrom_perfect ..)
  let enc := e.trans r.symm
  apply realize_matching_packing he enc (by simp) (H ::ₘ T)
  · rw [show lengths (H ::ₘ T) = H.length ::ₘ lengths T from map_cons ..,lT,hl,count]
    simp [triangleHamLengths,replicate_succ,← singleton_add,add_comm]
  · intro x y
    rw [cover]
    have eq := hr (enc x) (enc y)
    change m' (r (r.symm (e x))) = r (r.symm (e y)) ↔ _ at eq
    simp only [Equiv.apply_symm_apply,m',Equiv.symm_apply_apply,e.injective.eq_iff] at eq
    have criterion : x ≠ y ∧ m x ≠ y ↔ (enc x).1 ≠ (enc y).1 := by
      constructor
      · rintro ⟨ne,hm⟩ first
        exact hm (eq.mpr ⟨first,fun last => ne (enc.injective (Prod.ext first last))⟩)
      · intro diff
        exact ⟨fun h => diff (h ▸ rfl),fun h => diff (eq.mp h).1⟩
    by_cases h : (enc x).1 ≠ (enc y).1 <;> simp [criterion,h]

end BHP.Steiner
end

/- LayerAssembly -/
section
namespace BHP.Steiner
open SimpleGraph

theorem layer_assembly {U V K : Type*} [Fintype V] [Nonempty V] [Fintype K] [Nonempty K]
    {n t : ℕ} (he : Even n) (card : Fintype.card V = n)
    (sum : (triangleHamLengths n t 3).sum = edgeBudget n)
    (v : Fin 3 → K → V) (cover : ∀ x, ∃ i k, x = v i k)
    (c : K ≃ K) (f : K → K) (fi : Function.Involutive f) (ff : ∀ x, f x ≠ x)
    (color : K → Bool) (fc : ∀ x, color (f x) = !color x)
    (build : ∀ p : K ≃ K, (∀ x, color x = false → p x = x) → (∀ x, color (p x) = color x) →
      ∃ D : Deleted U V,
        (∀ k, v 0 k = v 1 (c k) ∨ D.mate 0 (v 0 k) = v 1 (c k)) ∧
        (∀ k, v 1 k = v 2 (c k) ∨ D.mate 1 (v 1 k) = v 2 (c k)) ∧
        (∀ k, D.mate 1 (v 0 k) = v 0 (f k)) ∧
        (∀ k, D.mate 0 (v 2 k) = v 2 (p.symm (f (p k))))) :
    Realizes n (triangleHamLengths n t 3) := by
  let q := c.trans c
  let a (k) := q (f (q.symm k))
  have ai : Function.Involutive a := by intro x; simp [a,fi (q.symm x)]
  have af (k) : a k ≠ k := fun e => ff (q.symm k) (by simpa [a] using congrArg q.symm e)
  obtain ⟨b,bi,bc,join⟩ := join_bipartite_matching a ai af color f fi fc
  obtain ⟨p,low,pc,eq⟩ := conjugate_bipartite f b fi bi color fc bc
  obtain ⟨D,c01,c12,fl,fr⟩ := build p low pc
  let l (k) := v 0 (q.symm k)
  let m (k) := v 1 (c.symm k)
  let r := v 2
  have connected : Joined (D.mate 0) (D.mate 1) := by
    apply join_columns l m r _ _ (D.invol _) (D.invol _) _ _ _ a b _ _ join
    · intro x; obtain ⟨i,k,rfl⟩ := cover x
      fin_cases i
      · exact ⟨q k,Or.inl (by simp [l])⟩
      · exact ⟨c k,Or.inr (.inl (by simp [m]))⟩
      · exact ⟨k,Or.inr (.inr rfl)⟩
    · intro k; simpa [l,m,q] using c01 (q.symm k)
    · intro k; simpa [m,r] using c12 (c.symm k)
    · intro k; simpa [l,a] using fl (q.symm k)
    · intro k; simpa [r,← eq] using fr k
  obtain ⟨H,T,len,tri,cov⟩ := D.triangles_off_two connected
  exact realize_triangles_matching he card _ (D.invol 2) (D.free 2) H T (len.trans card) tri cov sum

end BHP.Steiner
end

/- BoseEvenBase -/
section
namespace BHP.Steiner.BoseEven

abbrev K (d : ℕ) := Nonzero (0 : W d)
abbrev V (d : ℕ) := Pt (K d) Empty

private def f {d} (x : K d) : K d := ⟨-x.val,neg_ne_zero.mpr x.property⟩
private def v {d} (i : Fin 3) (x : K d) : V d := .inl (i,x)

theorem triangle_hamilton {d t : ℕ} (hd : 0 < d)
    (sum : (triangleHamLengths (6*d) t 3).sum = edgeBudget (6*d)) :
    Realizes (6*d) (triangleHamLengths (6*d) t 3) := by
  classical
  let _ : Nonempty (K d) := ⟨⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; contradiction⟩⟩
  let _ : Nonempty (V d) := ⟨v 0 (Classical.ofNonempty : K d)⟩
  let c := restrictPerm (dbl d).symm (half_zero d)
  have fi : Function.Involutive (@f d) := fun x => Subtype.ext (neg_neg _)
  have ff (x : K d) : f x ≠ x := fun e => neg_ne _ x.property (congrArg Subtype.val e)
  let color (x : K d) := decide (x.val < (f x).val)
  have fc (x : K d) : color (f x) = !color x := by
    simp only [color,fi x]
    have ne := (neg_ne _ x.property)
    change decide (-x.val < x.val) = !decide (x.val < -x.val)
    rcases lt_or_gt_of_ne ne with h|h <;> simp [h,not_lt_of_gt h]
  have card : Fintype.card (V d) = 6*d := by
    simp [V,Pt,K,Nonzero,Fintype.card_subtype_compl,W]; omega
  apply layer_assembly (U := Pt (W d) Empty) (by exact ⟨3*d,by omega⟩) card sum (@v d)
    (by rintro (⟨i,k⟩|a); exact ⟨i,k,rfl⟩; exact a.elim) c f fi ff color fc
  intro p _ _
  let P := extendPerm p
  let row (i : Fin 3) := if i=2 then (square d).rename P else square d
  have diagonal (i) (x : W d) : (row i).row x x = x := by
    by_cases e : i=2 <;> simp [row,e,Square.rename]
  let S := boseSystem row diagonal
  let D := holeLayers (0 : W d) S (by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨_,rfl⟩ | simp [S,boseSystem,Diagonals.third,Diagonals.riseThird,diagonal,
        boseDiag,Set.mem_range,zeroLayer]; exact ⟨_,rfl⟩)
  refine ⟨D,?_,?_,?_,?_⟩
  · intro k
    right; apply mate_of_third
    change (boseDiag row).third row (.inl (0,0)) (.inl (0,k.val)) = .inl (1,(c k).val)
    rw [Diagonals.same,if_neg k.property.symm]
    change Sum.inl (1,(square d).row 0 k.val) = _
    rw [val,zero_add]
    rfl
  · intro k
    right; apply mate_of_third
    change (boseDiag row).third row (.inl (1,0)) (.inl (1,k.val)) = .inl (2,(c k).val)
    rw [Diagonals.same,if_neg k.property.symm]
    change Sum.inl (2,(square d).row 0 k.val) = _
    rw [val,zero_add]
    rfl
  · intro k; apply (D.mate_iff ..).mpr
    change (boseDiag row).third row (.inl (0,k.val)) (.inl (0,-k.val)) = .inl (1,0)
    rw [Diagonals.same,if_neg (neg_ne _ k.property).symm]
    change Sum.inl (1,(square d).row k.val (-k.val)) = _
    simp [val]
  · intro k; apply (D.mate_iff ..).mpr
    let j := p.symm (f (p k))
    have ne : k.val ≠ j.val := fun eq => ff (p k) (by
      have h := congrArg p (Subtype.ext eq : k = j)
      simpa [j] using h.symm)
    change (boseDiag row).third row (.inl (2,k.val)) (.inl (2,j.val)) = .inl (0,0)
    rw [Diagonals.same,if_neg ne]
    change Sum.inl (0,P.symm ((square d).row (P k.val) (P j.val))) = _
    have pe : P j.val = -(p k).val := by simp [P,j,f]
    rw [pe,show P k.val = (p k).val from extendPerm_other ..,val,add_neg_cancel,half_zero]
    exact congrArg (fun x : W d => Sum.inl (0,x)) (P.symm_apply_eq.mpr (extendPerm_zero p).symm)

end BHP.Steiner.BoseEven
end

/- SkolemLayerSquare -/
section
namespace BHP.Steiner.SkolemEven

abbrev K (m : ℕ) := Fin m × Bool

def code (m : ℕ) : K m ≃ Fin (2*m) where
  toFun x := ⟨if x.2 then m+x.1.val else x.1.val,by have := x.1.isLt; split <;> omega⟩
  invFun j := (⟨if j.val < m then j.val else j.val-m,by have := j.isLt; split <;> omega⟩,decide (m ≤ j.val))
  left_inv := by rintro ⟨x,b⟩; have := x.isLt; cases b <;> apply Prod.ext
                 all_goals first | apply Fin.ext; simp | simp_all
  right_inv := by
    intro j; apply Fin.ext
    by_cases a : j.val < m
    · simp [a,Nat.not_le_of_gt a]
    · simp [a,Nat.le_of_not_gt a]

def col (m : ℕ) : Fin (2*m) ≃ K m where
  toFun x := (⟨x.val/2,by have := x.isLt; omega⟩,decide (x.val%2 = 1))
  invFun x := ⟨2*x.1.val+(if x.2 then 1 else 0),by have := x.1.isLt; split <;> omega⟩
  left_inv := by
    intro x; apply Fin.ext
    by_cases a : x.val%2=1 <;> simp [a] <;> omega
  right_inv := by rintro ⟨x,b⟩; cases b <;> apply Prod.ext
                  all_goals first | apply Fin.ext; dsimp; omega | simp

def square (m : ℕ) [NeZero m] : Square (K m) where
  row x := (code m).trans ((Equiv.addLeft (code m x)).trans (col m))
  comm x y := congrArg (col m) (add_comm (code m x) (code m y))

theorem val {m} [NeZero m] (x y : K m) :
    (square m).row x y = col m (code m x + code m y) := rfl

def z (m) [NeZero m] : K m := (0,false)
def f {m} [NeZero m] (k : K m) : K m := (-k.1,!k.2)
def cross (m) := (code m).trans (col m)

theorem code_zero (m) [NeZero m] : code m (z m) = 0 := rfl
theorem col_zero (m) [NeZero m] : col m 0 = z m := by apply Prod.ext <;> simp [col,z]
@[simp] theorem cross_zero (m) [NeZero m] : cross m (z m) = z m := (congrArg (col m) (code_zero m)).trans (col_zero m)
theorem cross_row {m} [NeZero m] (x : K m) : (square m).row (z m) x = cross m x := by
  rw [val,code_zero,zero_add]; rfl

@[simp] theorem diagonal {m} [NeZero m] (j : Fin m) (b) :
    (square m).row (j,b) (j,b) = (j,false) := by
  rw [val]
  have lt : 2*j.val < 2*m := by have := j.isLt; omega
  have same : (code m (j,b) + code m (j,b)).val = 2*j.val := by
    rw [Fin.val_add]
    change ((if b then m+j.val else j.val)+(if b then m+j.val else j.val))%(2*m) = 2*j.val
    cases b
    · simpa [two_mul] using Nat.mod_eq_of_lt lt
    · simp only [if_true]
      rw [show m+j.val+(m+j.val) = 2*j.val+2*m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
  apply Prod.ext
  · apply Fin.ext
    change (code m (j,b) + code m (j,b)).val / 2 = j.val
    rw [same]; omega
  · change decide ((code m (j,b) + code m (j,b)).val % 2 = 1) = false
    simp [same]

theorem flat_zero {m} [NeZero m] (k : K m) (hk : k ≠ z m) (hf : f k ≠ z m) :
    (square m).row k (f k) = z m := by
  rcases k with ⟨j,b⟩
  have nz : j ≠ 0 := by
    rintro rfl; cases b <;> simp [z,f] at hk hf
  have pos : 0 < j.val := by by_contra! h; exact nz (Fin.ext (by change j.val = 0; omega))
  have neg : (-j).val = m-j.val := by
    change (m-j.val)%m = _
    apply Nat.mod_eq_of_lt; have := j.isLt; omega
  have add : code m (j,b) + code m (f (j,b)) = 0 := by
    apply Fin.ext; rw [Fin.val_add]
    change ((if b then m+j.val else j.val)+(if !b then m+(-j).val else (-j).val))%(2*m) = 0
    rw [neg]
    have := j.isLt
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true]
    all_goals (convert Nat.mod_self (2*m) using 2; omega)
  rw [val,add,col_zero]

end BHP.Steiner.SkolemEven
end

/- SkolemEvenBase -/
section
namespace BHP.Steiner.SkolemEven

abbrev V (m : ℕ) [NeZero m] := Pt (Nonzero (z m)) Unit

private def v {m} [NeZero m] (i : Fin 3) (k : K m) : V m :=
  if h : k = z m then .inr () else .inl (i,⟨k,h⟩)

private theorem extend_flat {K V : Type*} (z : K) (v : K → V) (b : K → K)
    (bi : Function.Involutive b) (a : V → V) (ai : Function.Involutive a)
    (atZero : a (v z) = v (b z))
    (other : ∀ k, k ≠ z → b k ≠ z → a (v k) = v (b k)) (k) : a (v k) = v (b k) := by
  by_cases h : k = z
  · exact h ▸ atZero
  by_cases hb : b k = z
  · have h' := congrArg a atZero
    rw [ai,← hb,bi] at h'
    exact h'.symm
  · exact other k h hb

private def high {m} (p : K m ≃ K m) (keep : ∀ k, (p k).2 = k.2) : Fin m ≃ Fin m where
  toFun j := (p (j,true)).1
  invFun j := (p.symm (j,true)).1
  left_inv j := by
    have eq : ((p (j,true)).1,true) = p (j,true) := Prod.ext rfl (keep (j,true)).symm
    simp [eq]
  right_inv j := by
    have eq : ((p.symm (j,true)).1,true) = p.symm (j,true) :=
      Prod.ext rfl (by simpa using keep (p.symm (j,true)))
    simp [eq]

theorem triangle_hamilton {m t : ℕ} [NeZero m]
    (sum : (triangleHamLengths (6*m-2) t 3).sum = edgeBudget (6*m-2)) :
    Realizes (6*m-2) (triangleHamLengths (6*m-2) t 3) := by
  classical
  have pos : 0 < m := NeZero.pos _
  let _ : Nonempty (V m) := ⟨.inr ()⟩
  have card : Fintype.card (V m) = 6*m-2 := by
    simp [V,Pt,Nonzero,K,Fintype.card_subtype_compl]; omega
  have fi : Function.Involutive (@f m _) := by rintro ⟨j,b⟩; simp [f]
  have ff (k : K m) : f k ≠ k := by rintro eq; have := congrArg Prod.snd eq; cases h : k.2 <;> simp [f,h] at this
  apply layer_assembly (U := Pt (K m) Unit) (by exact ⟨3*m-1,by omega⟩) card sum (@v m _)
    (by rintro (⟨i,k⟩|⟨⟩)
        · exact ⟨i,k.val,by simp [v,k.property]⟩
        · exact ⟨0,z m,by simp [v]⟩)
    (cross m) f fi ff Prod.snd (fun _ => rfl)
  intro p low pc
  let perm (i : Fin 3) : K m ≃ K m := if i=2 then p else Equiv.refl _
  have keep (i) (k : K m) : (perm i k).2 = k.2 := by by_cases e : i=2 <;> simp [perm,e,pc]
  have fix (i) (j : Fin m) : perm i (j,false) = (j,false) := by
    by_cases e : i=2 <;> simp [perm,e,low (j,false) rfl]
  have unfix (i) (j : Fin m) : (perm i).symm (j,false) = (j,false) :=
    (perm i).symm_apply_eq.mpr (fix i j).symm
  let h (i) := high (perm i) (keep i)
  let row (i) := (square m).rename (perm i)
  have diag (i) (x : Fin m) (b) : (row i).row (x,b) (x,b) = (if b then h i x else x,false) := by
    change (perm i).symm ((square m).row (perm i (x,b)) (perm i (x,b))) = _
    cases b
    · simp [fix,unfix]
    · have E : perm i (x,true) = (h i x,true) := Prod.ext rfl (keep i _)
      simp [E,unfix]
  let S := skolemSystem row h diag
  let D := holeLayers (z m) S (by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨_,rfl⟩ | simp [z,S,skolemSystem,Diagonals.third,Diagonals.riseThird,diag,
        skolemDiag,Set.mem_range,zeroLayer])
  have bridge (i : Fin 3) (ine : i ≠ 2) (k : K m) :
      v i k = v (i+1) (cross m k) ∨ D.mate i (v i k) = v (i+1) (cross m k) := by
    by_cases kz : k = z m
    · subst k; exact .inl (by simp [v])
    have ck : cross m k ≠ z m := fun e => kz ((cross m).injective (e.trans (cross_zero m).symm))
    right; apply mate_of_third
    simp only [v,dif_neg kz,dif_neg ck]
    change (skolemDiag row h).third row (.inl (i,z m)) (.inl (i,k)) = .inl (i+1,cross m k)
    rw [Diagonals.same,if_neg (Ne.symm kz)]
    change Sum.inl (i+1,(perm i).symm ((square m).row (perm i (z m)) (perm i k))) = _
    simp [perm,ine,cross_row]
  have flat (i : Fin 3) (k : K m) :
      D.mate (i+1) (v i k) = v i ((perm i).symm (f (perm i k))) := by
    let R := perm i
    let b (k) := R.symm (f (R k))
    have bi : Function.Involutive b := by intro x; simp [b,fi (R x)]
    have bf (x) : b x ≠ x := fun eq => ff (R x) (by simpa [b] using congrArg R eq)
    have rz : R (z m) = z m := fix i 0
    apply extend_flat (z m) (v i) b bi (D.mate (i+1)) (D.invol _) _ _ k
    · have E : b (z m) = ((h i).symm 0,true) := by
        apply R.injective
        simp only [b,Equiv.apply_symm_apply,rz]
        have rhs : R ((h i).symm 0,true) = (h i ((h i).symm 0),true) := Prod.ext rfl (keep i _)
        rw [rhs,Equiv.apply_symm_apply]; simp [f,z]
      apply mate_of_third
      simp only [E,v,dif_neg (show ((h i).symm 0,true) ≠ z m by simp [z])]
      change (skolemDiag row h).third row (.inl (i+1,z m)) (.inr ()) =
        .inl (i,((h i).symm 0,true))
      fin_cases i <;> rfl
    · intro x xz bx
      apply (D.mate_iff ..).mpr
      simp only [v,dif_neg xz,dif_neg bx]
      change (skolemDiag row h).third row (.inl (i,x)) (.inl (i,b x)) = .inl (i+1,z m)
      rw [Diagonals.same,if_neg (bf x).symm]
      change Sum.inl (i+1,R.symm ((square m).row (R x) (R (b x)))) = _
      have expr : R (b x) = f (R x) := R.apply_symm_apply _
      have nz : R x ≠ z m := fun e => xz (R.injective (e.trans rz.symm))
      have other : f (R x) ≠ z m := fun e => bx (R.injective (expr.trans (e.trans rz.symm)))
      rw [expr,flat_zero (R x) nz other,show R.symm (z m) = z m from unfix i 0]
  refine ⟨D,bridge 0 (by decide),bridge 1 (by decide),?_,?_⟩
  · intro k; simpa [perm] using flat 0 k
  · intro k; simpa [perm] using flat 2 k

end BHP.Steiner.SkolemEven
end

/- EvenTriangleBase -/
section
namespace BHP

theorem even_triangle_residue {n t : ℕ} (hn : 15 ≤ n) (he : Even n)
    (hb : (triangleHamLengths n t 3).sum = edgeBudget n) : n%6 = 0 ∨ n%6 = 4 := by
  contrapose! hb
  obtain ⟨q,hq⟩ := he
  have rem : n%6 = 2 := by omega
  let a := n/6
  have en : n = 6*a+2 := by dsimp [a]; omega
  have en' : n-1 = 6*a+1 := by omega
  have div : n/2 = 3*a+1 := by omega
  have no : ¬ Odd n := fun ⟨w,hw⟩ => by omega
  rw [edgeBudget,if_neg no,Nat.choose_two_right,en',en,show (6*a+2)*(6*a+1) =
    ((3*a+1)*(6*a+1))*2 by ring,Nat.mul_div_cancel _ (by decide)]
  simp only [triangleHamLengths,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton]
  rw [← en,div,show (3*a+1)*(6*a+1) = 3*(6*a*a+3*a)+1 by ring]
  omega

theorem even_triangles_one_ham_of_total {n t : ℕ} (hn : 15 ≤ n) (he : Even n)
    (hb : (triangleHamLengths n t 3).sum = edgeBudget n) : Realizes n (triangleHamLengths n t 3) := by
  rcases even_triangle_residue hn he hb with zero|four
  · obtain ⟨d,rfl⟩ : ∃ d, n = 6*d := ⟨n/6,by omega⟩
    exact Steiner.BoseEven.triangle_hamilton (by omega) hb
  · let m := n/6+1
    have pos : 0 < m := by dsimp [m]; omega
    let _ : NeZero m := ⟨by omega⟩
    have eq : n = 6*m-2 := by dsimp [m]; omega
    rw [eq] at hb ⊢
    exact Steiner.SkolemEven.triangle_hamilton hb

end BHP
end

open BHP

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H3]
  intro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ caseH
  have ha : BHP.IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨_,t,k,_,hk,hu,rfl⟩ := caseH
  exact triangles_one_ham_of_add_three hn h1 h3
    (fun even _ budget => even_triangles_one_ham_of_total hn even budget)
    (add_three_to_k hn) k t (by omega) hu ha.total
