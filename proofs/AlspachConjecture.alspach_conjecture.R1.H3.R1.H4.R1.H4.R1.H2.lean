import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Ancestor lists with at most one Hamilton cycle. -/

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

/- SmallishShape -/
section
namespace BHP

def shape (n t f p k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}

theorem one_ham_shape {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) :
    ∃ k, (k = 0 ∨ 6 ≤ k ∧ k < n ∧ k ∈ a) ∧
      a = shape n (a.count 3) (a.count 4) (a.count 5) k := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  have hshape : a = Multiset.replicate (a.count 3) 3 + Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5 + s + {n} := by
    ext x
    simp only [s, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
      Multiset.count_singleton]
    have hb := ha.bounds x
    by_cases hm : x ∈ a
    · have h := hb hm
      split_ifs <;> simp_all <;> omega
    · have hz := Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hmem : k ∈ s := by simp [hk]
    obtain ⟨hm,hl,hu⟩ := Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k ≠ 0 by omega] using hshape⟩

theorem triangles_and_one_length {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : 2 ≤ a.count 3)
    (hf : a.count 4 = 0) (hp : a.count 5 = 0) :
    ∃ t k, 0 < t ∧ 3 ≤ k ∧ k < n ∧ a = Multiset.replicate t 3 + {k} + {n} := by
  obtain ⟨k,hk,he⟩ := one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc : Multiset.replicate (a.count 3) 3 = Multiset.replicate (a.count 3-1) 3 + {3} := by
      rw [← Multiset.replicate_one (a := 3), ← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k ≠ 0 by omega] using he⟩

end BHP
end

/- ManyFiveTransfer -/
section
namespace BHP.PentagonPatterns
open Multiset

private theorem iterate_pairs (trade : ∀ {n : ℕ}, 15 ≤ n → ∀ r : Multiset ℕ, (r.filter (5 < ·)).card ≤ 2 → Realizes n (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → Realizes n (5 ::ₘ 5 ::ₘ r)) {n} (hn : 15 ≤ n) (s : ℕ) (b : Multiset ℕ)
    (few : (b.filter (5 < ·)).card ≤ 2) :
    Realizes n (b + (replicate (2*s) 3 + replicate s 4)) → Realizes n (b + replicate (2*s) 5) := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    intro start
    let r := b + (replicate (2*s) 3 + replicate s 4)
    have source : b + (replicate (2*(s+1)) 3 + replicate (s+1) 4) = 3 ::ₘ 3 ::ₘ 4 ::ₘ r := by
      rw [show 2*(s+1) = 2*s+1+1 by omega]
      simp only [r,replicate_succ,← singleton_add]
      ac_rfl
    have no (v q : ℕ) (hv : v ≤ 5) : (replicate q v).filter (5 < ·) = 0 :=
      filter_eq_nil.mpr fun x hx => by have := eq_of_mem_replicate hx; omega
    have short : (r.filter (5 < ·)).card ≤ 2 := by
      simpa [r,filter_add,no 3 _ (by decide),no 4 _ (by decide)] using few
    have next := trade hn r short (source ▸ start)
    let c := 5 ::ₘ 5 ::ₘ b
    have good : (c.filter (5 < ·)).card ≤ 2 := by simpa [c] using few
    have before : 5 ::ₘ 5 ::ₘ r = c + (replicate (2*s) 3 + replicate s 4) := by simp [r,c]
    have after : c + replicate (2*s) 5 = b + replicate (2*(s+1)) 5 := by
      rw [show 2*(s+1) = 2*s+1+1 by omega]
      simp [c]
    rw [← after]
    exact ih c good (before ▸ next)

private theorem prepare {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (s : ℕ) (enough : 2*s+1 ≤ a.count 5) :
    ∃ d, a = d + replicate (2*s+1) 5 + {n} ∧ (∀ x ∈ d, 3 ≤ x ∧ x ≤ n-1) ∧
      ((d + {5} + {n}).filter (5 < ·)).card ≤ 2 := by
  have sub : replicate (2*s+1) 5 + {n} ≤ a := by
    apply le_iff_count.mpr
    intro x
    simp only [count_add,count_replicate,count_singleton]
    split_ifs <;> subst_vars <;> omega
  let d := a - (replicate (2*s+1) 5 + {n})
  have eq : d + replicate (2*s+1) 5 + {n} = a := (add_assoc ..).trans (tsub_add_cancel_of_le sub)
  have dc : d.count n = 0 := by
    have e : d.count n + 0 + 1 = 1 := calc
      _ = count n (d + replicate (2*s+1) 5 + {n}) := by
        rw [count_add,count_add,count_singleton_self,count_replicate,if_neg (show 5 ≠ n by omega)]
      _ = count n a := congrArg (count n) eq
      _ = 1 := hh
    omega
  have bounds (x) (hx : x ∈ d) : 3 ≤ x ∧ x ≤ n-1 := by
    have inA : x ∈ a := eq ▸ (by simp [hx])
    have := ha.bounds x inA
    have ne : x ≠ n := fun e => count_eq_zero.mp dc (e ▸ hx)
    omega
  let p (x : ℕ) := 6 ≤ x ∧ x < n
  have da : d ≤ a := by
    rw [← eq,add_assoc]
    exact Multiset.le_add_right .. 
  have small : (d.filter p).card ≤ 1 :=
    (card_le_card (filter_le_filter p da)).trans ha.middle
  have same : d.filter (5 < ·) = d.filter p :=
    Multiset.filter_congr (fun x hx => by have := bounds x hx; dsimp [p]; omega)
  refine ⟨d,eq.symm,bounds,?_⟩
  rw [filter_add,filter_add,same]
  have zero : ({5} : Multiset ℕ).filter (5 < ·) = 0 :=
    filter_eq_nil.mpr (by simp)
  have one : ({n} : Multiset ℕ).filter (5 < ·) = {n} :=
    filter_eq_self.mpr (by simpa using (show 5 < n by omega))
  rw [zero,one,add_zero,card_add,card_singleton]
  omega

theorem many_fives_of_pair_trade (trade : ∀ {n : ℕ}, 15 ≤ n → ∀ r : Multiset ℕ, (r.filter (5 < ·)).card ≤ 2 → Realizes n (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → Realizes n (5 ::ₘ 5 ::ₘ r)) {n : ℕ} (hn : 15 ≤ n)
    (hold : AlspachHolds (n-1)) {a : Multiset ℕ} (ha : IsAncestorList n a) (hh : a.count n = 1)
    (threshold : (Odd n ∧ (3*n-11)/2 ≤ a.count 5) ∨ (Even n ∧ 2*n-9 ≤ a.count 5)) :
    Realizes n a := by
  rcases threshold with ⟨odd,many⟩|⟨even,many⟩
  · let s := (n-5)/2
    obtain ⟨d,shape,bounds,few⟩ := prepare hn ha hh s (by dsimp [s]; omega)
    let c := d + (replicate s 3 + replicate s 4)
    have total := ha.total
    rw [shape] at total
    have budget := ((predecessor_budgets (n := n) (by omega)).1 odd).1
    have pred : Realizes (n-1) (c+{n-1}) := by
      apply hold
      · intro x hx
        rcases (show x ∈ d ∨ 3 = x ∨ 4 = x ∨ x = n-1 by
          simp [c] at hx; grind [eq_of_mem_replicate]) with h|h|h|h
        · exact bounds x h
        all_goals omega
      · obtain ⟨k,hk⟩ := odd
        simp only [c,sum_add,sum_replicate,smul_eq_mul,sum_singleton] at total ⊢
        dsimp [s] at *
        omega
    have init := HamTrianglePentagon.odd_extension hn odd c pred
    let b := d + {5} + {n}
    have start : Realizes n (b + (replicate (2*s) 3 + replicate s 4)) := by
      convert init using 1
      rw [show 2*s=s+s by omega,replicate_add]
      dsimp [b,c,s]
      ac_rfl
    have endList : a = b + replicate (2*s) 5 := by
      rw [shape]; simp only [b,replicate_succ,← singleton_add]; ac_rfl
    rw [endList]
    exact iterate_pairs trade hn s b few start
  · let s := (n-6)/2
    obtain ⟨d,shape,bounds,few⟩ := prepare hn ha hh s (by dsimp [s]; omega)
    let c := d + (replicate s 3 + replicate s 4)
    have total := ha.total
    rw [shape] at total
    have budget := ((predecessor_budgets (n := n) (by omega)).2 even).1
    have pred : Realizes (n-1) ((c+{n-1})+{n-2}) := by
      apply hold
      · intro x hx
        rcases (show x ∈ d ∨ 3 = x ∨ 4 = x ∨ x = n-1 ∨ x = n-2 by
          simp [c] at hx; grind [eq_of_mem_replicate]) with h|h|h|h|h
        · exact bounds x h
        all_goals omega
      · obtain ⟨k,hk⟩ := even
        simp only [c,sum_add,sum_replicate,smul_eq_mul,sum_singleton] at total ⊢
        dsimp [s] at *
        omega
    have init := EvenHamTriangle.extend hn even c pred
    let b := d + {5} + {n}
    have start : Realizes n (b + (replicate (2*s) 3 + replicate s 4)) := by
      convert init using 1
      rw [show 2*s=s+s by omega,replicate_add]
      dsimp [b,c,s]
      ac_rfl
    have endList : a = b + replicate (2*s) 5 := by
      rw [shape]; simp only [b,replicate_succ,← singleton_add]; ac_rfl
    rw [endList]
    exact iterate_pairs trade hn s b few start

end BHP.PentagonPatterns
end

open BHP

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H2]
  intro n hn trade h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ caseH
  have ha : BHP.IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  exact PentagonPatterns.many_fives_of_pair_trade (fun {_} => trade _) hn h1 ha caseH.1 caseH.2
