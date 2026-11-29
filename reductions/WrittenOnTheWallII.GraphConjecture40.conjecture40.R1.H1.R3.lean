import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1
import Mathlib

/-!
# Reduction of the bipartite residual step `R1.H1` of Written on the Wall II - Conjecture 40

This reduction isolates the exact capacity-matching statement needed to remove the residual
outside-neighbour cases. For a finite set family `A`, write `HP` for the all-but-one Hall
condition `|{t | |A t \ S| ≤ 1}| ≤ |S|` for every `S`.

`H1` asks for a rainbow linear forest with two distinct points from every set. `H2` is the
same statement with one prescribed point used at most once. The graph part proves that the
outside neighbourhoods of either colour class of a maximum induced forest satisfy `HP`, applies
`H2` on the two sides, and glues the resulting one-sided linear forests with one forest edge.
Thus `H2` alone implies `p + n + 1 ≤ 2 f` for every connected bipartite graph, and in particular
implies `R1.H1`; no block-class or outside-degree hypothesis remains.

The capacity sum `2 * |X| ≤ ∑ b ∈ N(X), c b` is not by itself sufficient: a slot matching may
use both slots of one set at the same point, and a capacitated matching may contain alternating
cycles. The missing inequality for the selected pairs is the Lovász inequality
`|X| + 1 ≤ |N_e(X)|` for every nonempty `X`, equivalently acyclicity, together with the simple
two-element and degree-capacity constraints.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3

open SimpleGraph

/-- The all-but-one Hall condition implies a rainbow linear forest with two distinct points
from every set. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B),
    (∀ S : Finset B,
      (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    ∃ e : T → B × B,
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t => s((e t).1, (e t).2)) ∧
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic ∧
      (∀ x a b c : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x a →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x b →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x c →
        a = b ∨ a = c ∨ b = c)

/-- The all-but-one Hall condition implies a rainbow linear forest with two distinct points
from every set and degree at most one at a prescribed point. -/
def H2 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (A : T → Finset B),
    (∀ S : Finset B,
      (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card) →
    ∀ v : B,
    ∃ e : T → B × B,
      (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t => s((e t).1, (e t).2)) ∧
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic ∧
      (∀ x a b c : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x a →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x b →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x c →
        a = b ∨ a = c ∨ b = c) ∧
      (∀ a b : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v a →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v b → a = b)

section

private lemma isAcyclic_of_all_adj_eq {W : Type*} (H : SimpleGraph W) (r : W)
    (hstar : ∀ a b : W, H.Adj a b → a = r ∨ b = r) : H.IsAcyclic := by
  intro u c hc
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ y _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ z _ h3 c3 =>
        have hnd : (x :: y :: c3.support).Nodup := hc.support_nodup
        rw [List.nodup_cons] at hnd
        have hx_not : x ∉ y :: c3.support := hnd.1
        have hy_nd : (y :: c3.support).Nodup := hnd.2
        rw [List.nodup_cons] at hy_nd
        have hy_not : y ∉ c3.support := hy_nd.1
        have hz_mem : z ∈ c3.support := c3.start_mem_support
        have hu_mem : u ∈ c3.support := c3.end_mem_support
        rcases hstar u x h1 with rfl | rfl
        · rcases hstar x y h2 with hxr | rfl
          · exact H.ne_of_adj h1 hxr.symm
          · exact hy_not hu_mem
        · rcases hstar y z h3 with hyx | rfl
          · exact H.ne_of_adj h2 hyx.symm
          · exact hx_not (List.mem_cons_of_mem _ hz_mem)

private lemma indep_add_one_le_forest {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (hn : 1 < Fintype.card W)
    (I : Finset W) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) :
    I.card + 1 ≤ H.largestInducedForestSize := by
  obtain ⟨w, hw⟩ : ∃ w : W, w ∉ I := by
    by_contra hall
    push Not at hall
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact hxy rfl
    | @cons _ z _ hxz _ => exact hind x (hall x) z (hall z) hxz
  let T : Finset W := insert w I
  have hTcard : T.card = I.card + 1 := Finset.card_insert_of_notMem hw
  have hTacyc : (H.induce (T : Set W)).IsAcyclic := by
    apply isAcyclic_of_all_adj_eq (H.induce (T : Set W)) ⟨w, Finset.mem_insert_self w I⟩
    intro a b hadj
    have ha : a.val = w ∨ a.val ∈ I := Finset.mem_insert.mp a.prop
    have hb : b.val = w ∨ b.val ∈ I := Finset.mem_insert.mp b.prop
    rcases ha with haw | haI
    · exact Or.inl (Subtype.ext haw)
    · rcases hb with hbw | hbI
      · exact Or.inr (Subtype.ext hbw)
      · exact (hind a.val haI b.val hbI hadj).elim
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card W, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨T, hTacyc, hTcard⟩

private lemma ncvr_exists_acyclic_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ F : Finset α, (G.induce (F : Set α)).IsAcyclic ∧
      F.card = G.largestInducedForestSize := by
  have hne : { n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    intro u
    exact False.elim (Finset.notMem_empty u.1 u.2)
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n } :=
    ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

private lemma ncvr_card_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Finset α) (hF : (G.induce (F : Set α)).IsAcyclic) :
    F.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨F, hF, rfl⟩

private lemma r2_isPathCover_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V} (hle : K ≤ G) {P : Finset (Finset V)} (hP : K.IsPathCover P) :
    G.IsPathCover P := by
  rcases hP with ⟨hdisj, hcov, hpaths⟩
  refine ⟨hdisj, hcov, ?_⟩
  intro s hs
  rcases hpaths s hs with ⟨u, w, p, hp, rfl⟩
  refine ⟨u, w, p.mapLe hle, hp.mapLe hle, ?_⟩
  rw [Walk.support_mapLe_eq_support]

end

section

private lemma p1_reach_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (ψ : V → W)
    (hψ : ∀ u w, G.Adj u w → ψ u = ψ w ∨ H.Adj (ψ u) (ψ w)) {u w : V}
    (h : G.Reachable u w) : H.Reachable (ψ u) (ψ w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    rcases hψ _ _ hadj with heq | hadj'
    · rw [heq]; exact ih
    · exact hadj'.reachable.trans ih

private lemma p1_path_interior {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (x : V) (hx : x ∈ p.support) :
    x = u ∨ x = v ∨ ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  induction p with
  | nil =>
    left
    simpa using hx
  | @cons u w v h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with hxu | hx
    · exact Or.inl hxu
    · rcases ih hp.1 hx with hxw | hxv | h3
      · subst hxw
        cases q with
        | nil => exact Or.inr (Or.inl rfl)
        | @cons _ w' _ h' q' =>
          refine Or.inr (Or.inr ⟨u, w', ?_, h.symm, h'⟩)
          intro huw
          apply hp.2
          rw [Walk.support_cons, List.mem_cons]
          right
          rw [huw]
          exact q'.start_mem_support
      · exact Or.inr (Or.inl hxv)
      · exact Or.inr (Or.inr h3)

private lemma p1_reachable_of_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) : G.Reachable x y :=
  (Walk.reachable (p.takeUntil x hx)).symm.trans (Walk.reachable (p.takeUntil y hy))

/-- A path whose vertex set contains a vertex `x` without two distinct neighbours can be
re-oriented to end at `x`. -/
private lemma p1_path_to_end {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (x : V) (hx : x ∈ p.support)
    (hdeg : ∀ a b, G.Adj x a → G.Adj x b → a = b) :
    ∃ (z : V) (q : G.Walk z x), q.IsPath ∧ q.support.toFinset = p.support.toFinset := by
  rcases p1_path_interior p hp x hx with rfl | rfl | ⟨a, b, hab, ha, hb⟩
  · refine ⟨v, p.reverse, hp.reverse, ?_⟩
    rw [Walk.support_reverse, List.toFinset_reverse]
  · exact ⟨u, p, hp, rfl⟩
  · exact (hab (hdeg a b ha hb)).elim

/-- Path cover from a linear forest given by a finite edge set: every edge is a bridge and no
vertex lies on three edges. -/
private lemma p1_linear_forest_cover {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hdiag : ∀ x y, s(x, y) ∈ E → x ≠ y)
    (hdeg : ∀ x a b c, s(x, a) ∈ E → s(x, b) ∈ E → s(x, c) ∈ E → a = b ∨ a = c ∨ b = c)
    (hbr : ∀ x y, s(x, y) ∈ E →
      ¬ (fromEdgeSet ((E.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y) :
    ∃ P : Finset (Finset V),
      (fromEdgeSet (E : Set (Sym2 V))).IsPathCover P ∧ P.card + E.card = Fintype.card V := by
  suffices hmain : ∀ E' : Finset (Sym2 V), E' ⊆ E → ∃ P : Finset (Finset V),
      (fromEdgeSet (E' : Set (Sym2 V))).IsPathCover P ∧ P.card + E'.card = Fintype.card V from
    hmain E (Finset.Subset.refl E)
  intro E'
  induction E' using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Finset.univ.image (fun x : V => ({x} : Finset V)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro s1 hs1 s2 hs2 hne_s
      rcases Finset.mem_image.mp hs1 with ⟨x1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨x2, _, rfl⟩
      rw [Finset.disjoint_singleton]
      intro hx
      exact hne_s (by rw [hx])
    · intro x _
      rw [Finset.mem_biUnion]
      exact ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_singleton_self x⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact ⟨x, x, Walk.nil, Walk.IsPath.nil, by simp⟩
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_empty,
        Finset.card_univ, Nat.add_zero]
  | @insert e E0 he ih =>
    intro hsub
    have hE0 : E0 ⊆ E := fun z hz => hsub (Finset.mem_insert_of_mem hz)
    have heE : e ∈ E := hsub (Finset.mem_insert_self e E0)
    obtain ⟨P0, hP0, hcard0⟩ := ih hE0
    obtain ⟨hdisj, hcov, hpaths⟩ := hP0
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : x ≠ y := hdiag x y heE
    have hle : fromEdgeSet (E0 : Set (Sym2 V)) ≤
        fromEdgeSet ((insert s(x, y) E0 : Finset (Sym2 V)) : Set (Sym2 V)) := by
      apply fromEdgeSet_mono
      intro z hz
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hz))
    have hadj : (fromEdgeSet ((insert s(x, y) E0 : Finset (Sym2 V)) : Set (Sym2 V))).Adj x y := by
      rw [fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hxy⟩
    have hnr : ¬ (fromEdgeSet (E0 : Set (Sym2 V))).Reachable x y := by
      intro hr
      apply hbr x y heE
      refine hr.mono (fromEdgeSet_mono ?_)
      intro z hz
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, hE0 (Finset.mem_coe.mp hz)⟩
      rintro rfl
      exact he (Finset.mem_coe.mp hz)
    have hdx : ∀ a b, (fromEdgeSet (E0 : Set (Sym2 V))).Adj x a →
        (fromEdgeSet (E0 : Set (Sym2 V))).Adj x b → a = b := by
      intro a b ha hb
      rw [fromEdgeSet_adj] at ha hb
      have ha' : s(x, a) ∈ E0 := Finset.mem_coe.mp ha.1
      have hb' : s(x, b) ∈ E0 := Finset.mem_coe.mp hb.1
      rcases hdeg x a b y (hE0 ha') (hE0 hb') heE with h | h | h
      · exact h
      · exact (he (h ▸ ha')).elim
      · exact (he (h ▸ hb')).elim
    have hdy : ∀ a b, (fromEdgeSet (E0 : Set (Sym2 V))).Adj y a →
        (fromEdgeSet (E0 : Set (Sym2 V))).Adj y b → a = b := by
      intro a b ha hb
      rw [fromEdgeSet_adj] at ha hb
      have ha' : s(y, a) ∈ E0 := Finset.mem_coe.mp ha.1
      have hb' : s(y, b) ∈ E0 := Finset.mem_coe.mp hb.1
      have heE' : s(y, x) ∈ E := Sym2.eq_swap ▸ heE
      have he' : s(y, x) ∉ E0 := Sym2.eq_swap ▸ he
      rcases hdeg y a b x (hE0 ha') (hE0 hb') heE' with h | h | h
      · exact h
      · exact (he' (h ▸ ha')).elim
      · exact (he' (h ▸ hb')).elim
    obtain ⟨s1, hs1P, hxs1⟩ : ∃ s ∈ P0, x ∈ s := by
      have := hcov (Finset.mem_univ x)
      rw [Finset.mem_biUnion] at this
      exact this
    obtain ⟨s2, hs2P, hys2⟩ : ∃ s ∈ P0, y ∈ s := by
      have := hcov (Finset.mem_univ y)
      rw [Finset.mem_biUnion] at this
      exact this
    obtain ⟨u1, v1, p1, hp1, hs1eq⟩ := hpaths s1 hs1P
    obtain ⟨u2, v2, p2, hp2, hs2eq⟩ := hpaths s2 hs2P
    have hx1 : x ∈ p1.support := by
      rw [hs1eq] at hxs1
      exact List.mem_toFinset.mp hxs1
    have hy2 : y ∈ p2.support := by
      rw [hs2eq] at hys2
      exact List.mem_toFinset.mp hys2
    have hs12 : s1 ≠ s2 := by
      intro h
      apply hnr
      have hy1 : y ∈ p1.support := by
        rw [← h, hs1eq] at hys2
        exact List.mem_toFinset.mp hys2
      exact p1_reachable_of_mem_support p1 hx1 hy1
    have hd12 : Disjoint s1 s2 := hdisj s1 hs1P s2 hs2P hs12
    obtain ⟨z1, q1, hq1, hq1s⟩ := p1_path_to_end p1 hp1 x hx1 hdx
    obtain ⟨z2, q2, hq2, hq2s⟩ := p1_path_to_end p2 hp2 y hy2 hdy
    rw [← hs1eq] at hq1s
    rw [← hs2eq] at hq2s
    let w := (q1.mapLe hle).append (Walk.cons hadj (q2.mapLe hle).reverse)
    have hwsupp : w.support = q1.support ++ q2.support.reverse := by
      simp only [w, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse,
        Walk.support_mapLe_eq_support]
    have hwpath : w.IsPath := by
      rw [Walk.isPath_def, hwsupp, List.nodup_append]
      refine ⟨hq1.support_nodup, List.nodup_reverse.mpr hq2.support_nodup, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 : a ∈ s1 := by
        rw [← hq1s]
        exact List.mem_toFinset.mpr ha
      have h2 : a ∈ s2 := by
        rw [← hq2s]
        exact List.mem_toFinset.mpr (List.mem_reverse.mp hb)
      exact Finset.disjoint_left.mp hd12 h1 h2
    have hwfin : s1 ∪ s2 = w.support.toFinset := by
      rw [hwsupp, List.toFinset_append, List.toFinset_reverse, hq1s, hq2s]
    have hs2P' : s2 ∈ P0.erase s1 := Finset.mem_erase.mpr ⟨fun h => hs12 h.symm, hs2P⟩
    have hnew : s1 ∪ s2 ∉ (P0.erase s1).erase s2 := by
      intro h
      have h3 := Finset.mem_erase.mp h
      have h4 := Finset.mem_erase.mp h3.2
      have hd := hdisj (s1 ∪ s2) h4.2 s1 hs1P h4.1
      exact Finset.disjoint_left.mp hd (Finset.mem_union_left _ hxs1) hxs1
    refine ⟨insert (s1 ∪ s2) ((P0.erase s1).erase s2), ⟨?_, ?_, ?_⟩, ?_⟩
    · have hkey : ∀ t ∈ (P0.erase s1).erase s2, Disjoint (s1 ∪ s2) t := by
        intro t ht
        have h3 := Finset.mem_erase.mp ht
        have h4 := Finset.mem_erase.mp h3.2
        rw [Finset.disjoint_union_left]
        exact ⟨hdisj s1 hs1P t h4.2 (Ne.symm h4.1), hdisj s2 hs2P t h4.2 (Ne.symm h3.1)⟩
      intro t1 ht1 t2 ht2 hne
      rcases Finset.mem_insert.mp ht1 with rfl | ht1'
      · rcases Finset.mem_insert.mp ht2 with rfl | ht2'
        · exact (hne rfl).elim
        · exact hkey t2 ht2'
      · rcases Finset.mem_insert.mp ht2 with rfl | ht2'
        · exact (hkey t1 ht1').symm
        · exact hdisj t1 (Finset.mem_erase.mp (Finset.mem_erase.mp ht1').2).2 t2
            (Finset.mem_erase.mp (Finset.mem_erase.mp ht2').2).2 hne
    · intro a _
      have := hcov (Finset.mem_univ a)
      rw [Finset.mem_biUnion] at this ⊢
      obtain ⟨t, htP, hat⟩ := this
      by_cases ht1 : t = s1
      · exact ⟨s1 ∪ s2, Finset.mem_insert_self _ _, Finset.mem_union_left _ (ht1 ▸ hat)⟩
      · by_cases ht2 : t = s2
        · exact ⟨s1 ∪ s2, Finset.mem_insert_self _ _, Finset.mem_union_right _ (ht2 ▸ hat)⟩
        · exact ⟨t, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, htP⟩⟩), hat⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨z1, z2, w, hwpath, hwfin⟩
      · obtain ⟨a, b, p, hp, hpe⟩ := hpaths t (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2
        refine ⟨a, b, p.mapLe hle, hp.mapLe hle, ?_⟩
        rw [Walk.support_mapLe_eq_support]
        exact hpe
    · rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem hs2P',
        Finset.card_erase_of_mem hs1P, Finset.card_insert_of_notMem he]
      have h1 : 0 < P0.card := Finset.card_pos.mpr ⟨s1, hs1P⟩
      have h2 : 0 < (P0.erase s1).card := Finset.card_pos.mpr ⟨s2, hs2P'⟩
      rw [Finset.card_erase_of_mem hs1P] at h2
      omega

/-- Exchange: adding to a subforest an independent set of vertices each having at most one
neighbour in it keeps the induced graph acyclic. -/
private lemma p1_exchange_acyclic {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U R D : Finset V) (hU : (G.induce (U : Set V)).IsAcyclic) (hRU : R ⊆ U)
    (hDU : ∀ d ∈ D, d ∉ U)
    (hDind : ∀ d ∈ D, ∀ d' ∈ D, ¬ G.Adj d d')
    (hD1 : ∀ d ∈ D, ∀ a ∈ R, ∀ b ∈ R, G.Adj d a → G.Adj d b → a = b) :
    (G.induce ((R ∪ D : Finset V) : Set V)).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  have hleaf : ∀ u w : ((R ∪ D : Finset V) : Set V), u.1 ∈ D →
      (G.induce ((R ∪ D : Finset V) : Set V)).Adj u w →
      ¬ ((G.induce ((R ∪ D : Finset V) : Set V)).deleteEdges {s(u, w)}).Reachable u w := by
    intro u w hu hadj hreach
    have hGw : G.Adj u.1 w.1 := hadj
    have hwR : w.1 ∈ R := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp w.2) with h | h
      · exact h
      · exact (hDind u.1 hu w.1 h hGw).elim
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact hGw.ne rfl
    | @cons _ z _ h _ =>
      rw [deleteEdges_adj] at h
      have hGz : G.Adj u.1 z.1 := h.1
      have hzR : z.1 ∈ R := by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp z.2) with h' | h'
        · exact h'
        · exact (hDind u.1 hu z.1 h' hGz).elim
      have hzw : z.1 = w.1 := hD1 u.1 hu z.1 hzR w.1 hwR hGz hGw
      apply h.2
      rw [Set.mem_singleton_iff, Subtype.ext hzw]
  intro u w hadj
  rw [isBridge_iff]
  by_cases hu : u.1 ∈ D
  · exact hleaf u w hu hadj
  by_cases hw : w.1 ∈ D
  · intro hreach
    apply hleaf w u hw hadj.symm
    rw [Sym2.eq_swap]
    exact hreach.symm
  have huR : u.1 ∈ R := (Finset.mem_union.mp (Finset.mem_coe.mp u.2)).resolve_right hu
  have hwR : w.1 ∈ R := (Finset.mem_union.mp (Finset.mem_coe.mp w.2)).resolve_right hw
  have huU : u.1 ∈ U := hRU huR
  have hwU : w.1 ∈ U := hRU hwR
  intro hreach
  classical
  let ψ : ((R ∪ D : Finset V) : Set V) → ((U : Set V)) := fun z =>
    if hz : z.1 ∈ U then ⟨z.1, hz⟩ else
      if hex : ∃ a, a ∈ R ∧ G.Adj z.1 a then ⟨hex.choose, hRU hex.choose_spec.1⟩
      else ⟨u.1, huU⟩
  have hψU : ∀ (z : ((R ∪ D : Finset V) : Set V)) (hz : z.1 ∈ U), ψ z = ⟨z.1, hz⟩ :=
    fun z hz => dif_pos hz
  have hbridge := (isAcyclic_iff_forall_adj_isBridge.mp hU)
    (show (G.induce (U : Set V)).Adj ⟨u.1, huU⟩ ⟨w.1, hwU⟩ from hadj)
  rw [isBridge_iff] at hbridge
  apply hbridge
  have key : ∀ y y' : ((R ∪ D : Finset V) : Set V), G.Adj y.1 y'.1 → y.1 ∉ U → y'.1 ∈ U →
      ψ y = ψ y' := by
    intro y y' hyy hy hy'
    have hyD : y.1 ∈ D := (Finset.mem_union.mp (Finset.mem_coe.mp y.2)).resolve_left
      (fun h => hy (hRU h))
    have hy'R : y'.1 ∈ R := (Finset.mem_union.mp (Finset.mem_coe.mp y'.2)).resolve_right
      (fun h => hDU _ h hy')
    have hex : ∃ a, a ∈ R ∧ G.Adj y.1 a := ⟨y'.1, hy'R, hyy⟩
    rw [hψU y' hy']
    have h1 : ψ y = ⟨hex.choose, hRU hex.choose_spec.1⟩ := by
      dsimp only [ψ]
      rw [dif_neg hy, dif_pos hex]
    rw [h1]
    exact Subtype.ext (hD1 y.1 hyD _ hex.choose_spec.1 _ hy'R hex.choose_spec.2 hyy)
  have hmap := p1_reach_map
    (H := (G.induce (U : Set V)).deleteEdges {s(⟨u.1, huU⟩, ⟨w.1, hwU⟩)}) ψ ?_ hreach
  · rwa [hψU u huU, hψU w hwU] at hmap
  intro z z' hzz
  rw [deleteEdges_adj] at hzz
  obtain ⟨hG, hne⟩ := hzz
  have hG' : G.Adj z.1 z'.1 := hG
  by_cases hz : z.1 ∈ U
  · by_cases hz' : z'.1 ∈ U
    · right
      rw [hψU z hz, hψU z' hz', deleteEdges_adj]
      refine ⟨hG', ?_⟩
      intro hmem
      apply hne
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext (Subtype.mk.inj h1), Subtype.ext (Subtype.mk.inj h2)⟩
      · exact Or.inr ⟨Subtype.ext (Subtype.mk.inj h1), Subtype.ext (Subtype.mk.inj h2)⟩
    · left
      exact (key z' z hG'.symm hz' hz).symm
  · by_cases hz' : z'.1 ∈ U
    · left
      exact key z z' hG' hz hz'
    · exfalso
      have hzD : z.1 ∈ D := (Finset.mem_union.mp (Finset.mem_coe.mp z.2)).resolve_left
        (fun h => hz (hRU h))
      have hz'D : z'.1 ∈ D := (Finset.mem_union.mp (Finset.mem_coe.mp z'.2)).resolve_left
        (fun h => hz' (hRU h))
      exact hDind _ hzD _ hz'D hG'

/-- The all-but-one Hall condition HP for the neighbourhoods, inside a maximum induced forest
`U`, of the outside vertices of one colour. -/
private lemma p1_hp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (c : V → κ)
    (hc : ∀ u w, G.Adj u w → c u ≠ c w)
    (U : Finset V) (hU : (G.induce (U : Set V)).IsAcyclic)
    (hmax : ∀ W : Finset V, (G.induce (W : Set V)).IsAcyclic → W.card ≤ U.card) (i : κ)
    (S : Finset V) :
    (Finset.univ.filter (fun t : {t : V // t ∉ U ∧ c t = i} =>
      ((U.filter (fun x => G.Adj t.1 x)) \ S).card ≤ 1)).card ≤ S.card := by
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = (Finset.univ.filter
      (fun t : {t : V // t ∉ U ∧ c t = i} =>
        ((U.filter (fun x => G.Adj t.1 x)) \ S).card ≤ 1)).image Subtype.val := ⟨_, rfl⟩
  have hDcard : D.card = (Finset.univ.filter (fun t : {t : V // t ∉ U ∧ c t = i} =>
      ((U.filter (fun x => G.Adj t.1 x)) \ S).card ≤ 1)).card := by
    rw [hD]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hmem : ∀ d ∈ D, d ∉ U ∧ c d = i ∧ ((U.filter (fun x => G.Adj d x)) \ S).card ≤ 1 := by
    intro d hd
    rw [hD, Finset.mem_image] at hd
    obtain ⟨t, ht, rfl⟩ := hd
    exact ⟨t.2.1, t.2.2, (Finset.mem_filter.mp ht).2⟩
  have hac := p1_exchange_acyclic G U (U \ S) D hU Finset.sdiff_subset
    (fun d hd => (hmem d hd).1)
    (fun d hd d' hd' hadj => hc d d' hadj ((hmem d hd).2.1.trans (hmem d' hd').2.1.symm))
    (fun d hd a ha b hb hda hdb => Finset.card_le_one.mp (hmem d hd).2.2 a
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hda⟩,
        (Finset.mem_sdiff.mp ha).2⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hdb⟩,
        (Finset.mem_sdiff.mp hb).2⟩))
  have h1 := hmax _ hac
  have hdisj : Disjoint (U \ S) D :=
    Finset.disjoint_left.mpr (fun x hx hxD => (hmem x hxD).1 (Finset.mem_sdiff.mp hx).1)
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 : U.card ≤ (U \ S).card + S.card := by
    rw [Finset.card_sdiff_add_card]
    exact Finset.card_le_card Finset.subset_union_left
  rw [← hDcard]
  omega

/-- One colour side: from Theorem BL, a set of edges between the outside vertices of colour `i` and
the maximum induced forest `U` forming a linear forest with degree two at every such outside
vertex and degree at most one at the prescribed forest vertex `v`. -/
private lemma p1_side {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V → Fin 2) (hc : ∀ u w, G.Adj u w → c u ≠ c w)
    (U : Finset V) (hU : (G.induce (U : Set V)).IsAcyclic)
    (hmax : ∀ W : Finset V, (G.induce (W : Set V)).IsAcyclic → W.card ≤ U.card)
    (h2 : H2)
    (i : Fin 2)
    (v : V) (hvU : v ∈ U) :
    ∃ E : Finset (Sym2 V),
      (∀ p q, s(p, q) ∈ E →
        G.Adj p q ∧ ((p ∉ U ∧ c p = i ∧ q ∈ U) ∨ (q ∉ U ∧ c q = i ∧ p ∈ U))) ∧
      E.card = 2 * (Finset.univ.filter (fun z : V => z ∉ U ∧ c z = i)).card ∧
      (∀ x p q r, s(x, p) ∈ E → s(x, q) ∈ E → s(x, r) ∈ E → p = q ∨ p = r ∨ q = r) ∧
      (∀ p q, s(v, p) ∈ E → s(v, q) ∈ E → p = q) ∧
      (∀ x y, s(x, y) ∈ E →
        ¬ (fromEdgeSet ((E.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y) := by
  classical
  obtain ⟨e, he1, hinj, hacyc, hdeg, hv⟩ := h2
    (T := {t : V // t ∉ U ∧ c t = i}) (B := V)
    (fun t : {t : V // t ∉ U ∧ c t = i} => U.filter (fun x => G.Adj t.1 x))
    (p1_hp G c hc U hU hmax i) v
  obtain ⟨Pg, hPg⟩ : ∃ Pg : SimpleGraph V, Pg = SimpleGraph.fromRel
      (fun x y : V => ∃ t : {t : V // t ∉ U ∧ c t = i}, e t = (x, y)) := ⟨_, rfl⟩
  rw [← hPg] at hacyc hdeg hv
  let X : {t : V // t ∉ U ∧ c t = i} → Bool → V := fun t k => cond k (e t).1 (e t).2
  have hXU : ∀ t k, X t k ∈ U := by
    intro t k
    cases k
    · exact (Finset.mem_filter.mp (he1 t).2.1).1
    · exact (Finset.mem_filter.mp (he1 t).1).1
  have hXadj : ∀ t k, G.Adj t.1 (X t k) := by
    intro t k
    cases k
    · exact (Finset.mem_filter.mp (he1 t).2.1).2
    · exact (Finset.mem_filter.mp (he1 t).1).2
  have hXne : ∀ t k, X t k ≠ X t (!k) := by
    intro t k
    cases k
    · exact (he1 t).2.2.symm
    · exact (he1 t).2.2
  have hXP : ∀ t k, Pg.Adj (X t k) (X t (!k)) := by
    intro t k
    rw [hPg, SimpleGraph.fromRel_adj]
    refine ⟨hXne t k, ?_⟩
    cases k
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl ⟨t, rfl⟩
  have hXs : ∀ t k, s(X t k, X t (!k)) = s((e t).1, (e t).2) := by
    intro t k
    cases k
    · exact Sym2.eq_swap
    · rfl
  have hfin : ∀ t k t' k', X t k = X t' k' → X t (!k) = X t' (!k') → t = t' := by
    intro t k t' k' h1 h2
    apply hinj
    show s((e t).1, (e t).2) = s((e t').1, (e t').2)
    rw [← hXs t k, ← hXs t' k', h1, h2]
  obtain ⟨E, hEdef⟩ : ∃ E : Finset (Sym2 V), E = (Finset.univ :
      Finset ({t : V // t ∉ U ∧ c t = i} × Bool)).image
        (fun tk => s(tk.1.1, X tk.1 tk.2)) := ⟨_, rfl⟩
  have hE : ∀ p q, s(p, q) ∈ E → ∃ t k, (p = t.1 ∧ q = X t k) ∨ (q = t.1 ∧ p = X t k) := by
    intro p q h
    rw [hEdef] at h
    obtain ⟨⟨t, k⟩, _, htk⟩ := Finset.mem_image.mp h
    rw [Sym2.eq_iff] at htk
    rcases htk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨t, k, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨t, k, Or.inr ⟨h1.symm, h2.symm⟩⟩
  have hEU : ∀ x p, x ∈ U → s(x, p) ∈ E → ∃ t k, p = t.1 ∧ x = X t k := by
    intro x p hx h
    obtain ⟨t, k, h' | h'⟩ := hE x p h
    · exact (t.2.1 (h'.1 ▸ hx)).elim
    · exact ⟨t, k, h'⟩
  have hEN : ∀ x p, x ∉ U → s(x, p) ∈ E → ∃ t k, x = t.1 ∧ p = X t k := by
    intro x p hx h
    obtain ⟨t, k, h' | h'⟩ := hE x p h
    · exact ⟨t, k, h'⟩
    · exact (hx (h'.2 ▸ hXU t k)).elim
  have hbool : ∀ k k' : Bool, k ≠ k' → k' = !k := by decide
  refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h
    obtain ⟨t, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hE p q h
    · exact ⟨hXadj t k, Or.inl ⟨t.2.1, t.2.2, hXU t k⟩⟩
    · exact ⟨(hXadj t k).symm, Or.inr ⟨t.2.1, t.2.2, hXU t k⟩⟩
  · rw [hEdef, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_subtype, Nat.mul_comm]
    rintro ⟨t, k⟩ ⟨t', k'⟩ h
    simp only at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have htt : t = t' := Subtype.ext h1
      subst htt
      have hkk : k = k' := by
        by_contra hne
        have hk' : k' = !k := hbool k k' hne
        rw [hk'] at h2
        exact hXne t k h2
      rw [hkk]
    · exact (t.2.1 (h1 ▸ hXU t' k')).elim
  · intro x p q r hp hq hr
    by_cases hx : x ∈ U
    · obtain ⟨tp, kp, hp1, hp2⟩ := hEU x p hx hp
      obtain ⟨tq, kq, hq1, hq2⟩ := hEU x q hx hq
      obtain ⟨tr, kr, hr1, hr2⟩ := hEU x r hx hr
      have hap : Pg.Adj x (X tp (!kp)) := by
        rw [hp2]
        exact hXP tp kp
      have haq : Pg.Adj x (X tq (!kq)) := by
        rw [hq2]
        exact hXP tq kq
      have har : Pg.Adj x (X tr (!kr)) := by
        rw [hr2]
        exact hXP tr kr
      rcases hdeg x _ _ _ hap haq har with h | h | h
      · left
        rw [hp1, hq1, hfin tp kp tq kq (hp2.symm.trans hq2) h]
      · right
        left
        rw [hp1, hr1, hfin tp kp tr kr (hp2.symm.trans hr2) h]
      · right
        right
        rw [hq1, hr1, hfin tq kq tr kr (hq2.symm.trans hr2) h]
    · obtain ⟨tp, kp, hp1, hp2⟩ := hEN x p hx hp
      obtain ⟨tq, kq, hq1, hq2⟩ := hEN x q hx hq
      obtain ⟨tr, kr, hr1, hr2⟩ := hEN x r hx hr
      have e1 : tq = tp := Subtype.ext (hq1.symm.trans hp1)
      have e2 : tr = tp := Subtype.ext (hr1.symm.trans hp1)
      rw [e1] at hq2
      rw [e2] at hr2
      rw [hp2, hq2, hr2]
      cases kp <;> cases kq <;> cases kr <;> simp
  · intro p q hp hq
    obtain ⟨tp, kp, hp1, hp2⟩ := hEU v p hvU hp
    obtain ⟨tq, kq, hq1, hq2⟩ := hEU v q hvU hq
    have hap : Pg.Adj v (X tp (!kp)) := by
      rw [hp2]
      exact hXP tp kp
    have haq : Pg.Adj v (X tq (!kq)) := by
      rw [hq2]
      exact hXP tq kq
    rw [hp1, hq1, hfin tp kp tq kq (hp2.symm.trans hq2) (hv _ _ hap haq)]
  · have hbr0 : ∀ (t0 : {t : V // t ∉ U ∧ c t = i}) (k0 : Bool),
        ¬ (fromEdgeSet ((E.erase s(t0.1, X t0 k0) : Finset (Sym2 V)) :
          Set (Sym2 V))).Reachable t0.1 (X t0 k0) := by
      intro t0 k0 hreach
      have hbP := (isAcyclic_iff_forall_adj_isBridge.mp hacyc) (hXP t0 k0)
      rw [isBridge_iff] at hbP
      apply hbP
      let ψ : V → V := fun z =>
        if h : z ∉ U ∧ c z = i then (if z = t0.1 then X t0 (!k0) else X ⟨z, h⟩ true) else z
      have hψT : ∀ t : {t : V // t ∉ U ∧ c t = i},
          ψ t.1 = if t.1 = t0.1 then X t0 (!k0) else X t true := fun t => dif_pos t.2
      have hψU : ∀ z, z ∈ U → ψ z = z := fun z hz => dif_neg (fun h => h.1 hz)
      have hkey : ∀ t k, (t, k) ≠ (t0, k0) →
          (ψ t.1 = ψ (X t k) ∨
            (Pg.deleteEdges {s(X t0 k0, X t0 (!k0))}).Adj (ψ t.1) (ψ (X t k))) := by
        intro t k hne
        rw [hψT t, hψU _ (hXU t k)]
        by_cases ht : t = t0
        · subst ht
          rw [if_pos rfl]
          left
          have hk : k = !k0 := hbool k0 k (fun h => hne (by rw [h]))
          rw [hk]
        · rw [if_neg (fun h => ht (Subtype.ext h))]
          cases k
          · right
            rw [deleteEdges_adj]
            refine ⟨hXP t true, ?_⟩
            intro hmem
            rw [Set.mem_singleton_iff] at hmem
            apply ht
            apply hinj
            show s((e t).1, (e t).2) = s((e t0).1, (e t0).2)
            rw [← hXs t0 k0]
            exact hmem
          · left
            rfl
      have hmap := p1_reach_map (H := Pg.deleteEdges {s(X t0 k0, X t0 (!k0))}) ψ ?_ hreach
      · rw [hψT t0, if_pos rfl, hψU _ (hXU t0 k0)] at hmap
        exact hmap.symm
      intro p q hpq
      rw [fromEdgeSet_adj] at hpq
      obtain ⟨hmem, _⟩ := hpq
      rw [Finset.mem_coe, Finset.mem_erase] at hmem
      obtain ⟨hne2, hin⟩ := hmem
      obtain ⟨t, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hE p q hin
      · apply hkey t k
        intro h
        apply hne2
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
      · have h3 := hkey t k (by
          intro h
          apply hne2
          rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, Sym2.eq_swap])
        rcases h3 with h3 | h3
        · exact Or.inl h3.symm
        · exact Or.inr h3.symm
    intro x y hxy
    obtain ⟨t, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hE x y hxy
    · exact hbr0 t k
    · intro h
      rw [Sym2.eq_swap] at h
      exact hbr0 t k h.symm

/-- The two one-sided linear forests and one edge of the maximum induced forest `U` form a linear
forest with `2 (n - f) + 1` edges, hence a path cover with `2 f - n - 1` paths, as soon as the
outside neighbourhoods of `U` are in the block class. -/
private lemma k2_bipartite_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 1 < Fintype.card V) (c : V → Fin 2)
    (hc : ∀ u w, G.Adj u w → c u ≠ c w) (U : Finset V) (hU : (G.induce (U : Set V)).IsAcyclic)
    (hUcard : U.card = G.largestInducedForestSize) (h2 : H2) :
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize := by
  classical
  have hmax : ∀ W : Finset V, (G.induce (W : Set V)).IsAcyclic → W.card ≤ U.card := by
    intro W hW
    rw [hUcard]
    exact ncvr_card_le_largestInducedForestSize G W hW
  obtain ⟨a, haU, b, hbU, hab⟩ : ∃ a ∈ U, ∃ b ∈ U, G.Adj a b := by
    by_contra hno
    push Not at hno
    have := indep_add_one_le_forest G hconn hn U hno
    omega
  have hcab : c a ≠ c b := hc a b hab
  have hfin2 : ∀ x y z : Fin 2, y ≠ z → x = y ∨ x = z := by decide
  have hpig : ∀ z, c z = c a ∨ c z = c b := fun z => hfin2 (c z) (c a) (c b) hcab
  obtain ⟨E0, h0form, h0card, h0deg, h0v, h0br⟩ := p1_side G c hc U hU hmax h2 (c b) a haU
  obtain ⟨E1, h1form, h1card, h1deg, h1v, h1br⟩ := p1_side G c hc U hU hmax h2 (c a) b hbU
  obtain ⟨s0, hs0⟩ : ∃ s0 : V → Prop, s0 = fun z => (z ∈ U ↔ c z = c a) := ⟨_, rfl⟩
  have hs0a : s0 a := by
    rw [hs0]
    exact ⟨fun _ => rfl, fun _ => haU⟩
  have hs0b : ¬ s0 b := by
    rw [hs0]
    intro h
    exact hcab (h.mp hbU).symm
  have h0side : ∀ p q, s(p, q) ∈ E0 → s0 p ∧ s0 q := by
    have key : ∀ p q, G.Adj p q → p ∉ U → c p = c b → q ∈ U → s0 p ∧ s0 q := by
      intro p q hadj hp hcp hq
      rw [hs0]
      refine ⟨⟨fun h => (hp h).elim, fun h => (hcab (h.symm.trans hcp)).elim⟩,
        ⟨fun _ => ?_, fun _ => hq⟩⟩
      rcases hpig q with h | h
      · exact h
      · exact (hc p q hadj (hcp.trans h.symm)).elim
    intro p q h
    obtain ⟨hadj, ⟨hp, hcp, hq⟩ | ⟨hq, hcq, hp⟩⟩ := h0form p q h
    · exact key p q hadj hp hcp hq
    · exact (key q p hadj.symm hq hcq hp).symm
  have h1side : ∀ p q, s(p, q) ∈ E1 → ¬ s0 p ∧ ¬ s0 q := by
    have key : ∀ p q, G.Adj p q → p ∉ U → c p = c a → q ∈ U → ¬ s0 p ∧ ¬ s0 q := by
      intro p q hadj hp hcp hq
      rw [hs0]
      refine ⟨fun h => hp (h.mpr hcp), fun h => ?_⟩
      exact hc p q hadj (hcp.trans (h.mp hq).symm)
    intro p q h
    obtain ⟨hadj, ⟨hp, hcp, hq⟩ | ⟨hq, hcq, hp⟩⟩ := h1form p q h
    · exact key p q hadj hp hcp hq
    · exact (key q p hadj.symm hq hcq hp).symm
  obtain ⟨E, hEdef⟩ : ∃ E : Finset (Sym2 V), E = insert s(a, b) (E0 ∪ E1) := ⟨_, rfl⟩
  have hEcases : ∀ p q, s(p, q) ∈ E → s(p, q) = s(a, b) ∨ s(p, q) ∈ E0 ∨ s(p, q) ∈ E1 := by
    intro p q h
    rw [hEdef, Finset.mem_insert, Finset.mem_union] at h
    exact h
  have hab_cases : ∀ p q, s(p, q) = s(a, b) → (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    intro p q h
    exact Sym2.eq_iff.mp h
  have hEadj : ∀ p q, s(p, q) ∈ E → G.Adj p q := by
    intro p q h
    rcases hEcases p q h with h | h | h
    · rcases hab_cases p q h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · exact (h0form p q h).1
    · exact (h1form p q h).1
  have hnab : s(a, b) ∉ E0 ∪ E1 := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hs0b (h0side a b h).2
    · exact (h1side a b h).1 hs0a
  have hdisj01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro z
    induction z using Sym2.ind with
    | _ p q =>
      intro h0 h1
      exact (h1side p q h1).1 (h0side p q h0).1
  have hEcard : E.card = 1 + E0.card + E1.card := by
    rw [hEdef, Finset.card_insert_of_notMem hnab, Finset.card_union_of_disjoint hdisj01]
    omega
  have hcount : (Finset.univ.filter (fun z : V => z ∉ U ∧ c z = c b)).card +
      (Finset.univ.filter (fun z : V => z ∉ U ∧ c z = c a)).card = Fintype.card V - U.card := by
    rw [← Finset.card_compl, ← Finset.card_union_of_disjoint]
    · congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro h
        rcases hpig z with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl ⟨h, h'⟩
    · rw [Finset.disjoint_left]
      intro z h1 h2
      exact hcab ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
  have hdegE : ∀ x p q r, s(x, p) ∈ E → s(x, q) ∈ E → s(x, r) ∈ E → p = q ∨ p = r ∨ q = r := by
    have hgen : ∀ (E' : Finset (Sym2 V)) (x : V),
        (∀ p q r, s(x, p) ∈ E' → s(x, q) ∈ E' → s(x, r) ∈ E' → p = q ∨ p = r ∨ q = r) →
        (∀ p, s(x, p) = s(a, b) → ∀ q r, s(x, q) ∈ E' → s(x, r) ∈ E' → q = r) →
        ∀ p q r, (s(x, p) = s(a, b) ∨ s(x, p) ∈ E') → (s(x, q) = s(a, b) ∨ s(x, q) ∈ E') →
          (s(x, r) = s(a, b) ∨ s(x, r) ∈ E') → p = q ∨ p = r ∨ q = r := by
      intro E' x hd hv' p q r hp hq hr
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr
      · exact Or.inl (Sym2.congr_right.mp (hp.trans hq.symm))
      · exact Or.inl (Sym2.congr_right.mp (hp.trans hq.symm))
      · exact Or.inr (Or.inl (Sym2.congr_right.mp (hp.trans hr.symm)))
      · exact Or.inr (Or.inr (hv' p hp q r hq hr))
      · exact Or.inr (Or.inr (Sym2.congr_right.mp (hq.trans hr.symm)))
      · exact Or.inr (Or.inl (hv' q hq p r hp hr))
      · exact Or.inl (hv' r hr p q hp hq)
      · exact hd p q r hp hq hr
    intro x p q r hp hq hr
    by_cases hx : s0 x
    · have hconv : ∀ p, s(x, p) ∈ E → s(x, p) = s(a, b) ∨ s(x, p) ∈ E0 := by
        intro p h
        rcases hEcases x p h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact ((h1side x p h).1 hx).elim
      refine hgen E0 x (h0deg x) ?_ p q r (hconv p hp) (hconv q hq) (hconv r hr)
      intro p' hp' q' r' hq' hr'
      have hxa : x = a := by
        rcases hab_cases x p' hp' with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hs0b (h ▸ hx)).elim
      rw [hxa] at hq' hr'
      exact h0v q' r' hq' hr'
    · have hconv : ∀ p, s(x, p) ∈ E → s(x, p) = s(a, b) ∨ s(x, p) ∈ E1 := by
        intro p h
        rcases hEcases x p h with h | h | h
        · exact Or.inl h
        · exact (hx (h0side x p h).1).elim
        · exact Or.inr h
      refine hgen E1 x (h1deg x) ?_ p q r (hconv p hp) (hconv q hq) (hconv r hr)
      intro p' hp' q' r' hq' hr'
      have hxb : x = b := by
        rcases hab_cases x p' hp' with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hx (h ▸ hs0a)).elim
        · exact h
      rw [hxb] at hq' hr'
      exact h1v q' r' hq' hr'
  have hbrE : ∀ x y, s(x, y) ∈ E →
      ¬ (fromEdgeSet ((E.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y := by
    intro x y hxy hreach
    have hedge : ∀ p q, (fromEdgeSet ((E.erase s(x, y) : Finset (Sym2 V)) :
        Set (Sym2 V))).Adj p q →
        s(p, q) ≠ s(x, y) ∧ p ≠ q ∧ (s(p, q) = s(a, b) ∨ s(p, q) ∈ E0 ∨ s(p, q) ∈ E1) := by
      intro p q hpq
      rw [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_erase] at hpq
      exact ⟨hpq.1.1, hpq.2, hEcases p q hpq.1.2⟩
    rcases hEcases x y hxy with h | h | h
    · have hmap := p1_reach_map (H := (⊥ : SimpleGraph Prop)) s0 ?_ hreach
      · rw [reachable_bot] at hmap
        rcases hab_cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs0b (hmap ▸ hs0a)
        · exact hs0b (hmap.symm ▸ hs0a)
      intro p q hpq
      left
      obtain ⟨hne, _, h' | h' | h'⟩ := hedge p q hpq
      · exact (hne (h'.trans h.symm)).elim
      · exact propext ⟨fun _ => (h0side p q h').2, fun _ => (h0side p q h').1⟩
      · exact propext ⟨fun hp => ((h1side p q h').1 hp).elim, fun hq => ((h1side p q h').2 hq).elim⟩
    · apply h0br x y h
      have hmap := p1_reach_map
        (H := fromEdgeSet ((E0.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V)))
        (fun z => if s0 z then z else a) ?_ hreach
      · simp only [if_pos (h0side x y h).1, if_pos (h0side x y h).2] at hmap
        exact hmap
      intro p q hpq
      obtain ⟨hne, hpq', h' | h' | h'⟩ := hedge p q hpq
      · left
        rcases hab_cases p q h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [if_pos hs0a, if_neg hs0b]
        · simp only [if_pos hs0a, if_neg hs0b]
      · right
        simp only [if_pos (h0side p q h').1, if_pos (h0side p q h').2]
        rw [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_erase]
        exact ⟨⟨hne, h'⟩, hpq'⟩
      · left
        simp only [if_neg (h1side p q h').1, if_neg (h1side p q h').2]
    · apply h1br x y h
      have hmap := p1_reach_map
        (H := fromEdgeSet ((E1.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V)))
        (fun z => if s0 z then b else z) ?_ hreach
      · simp only [if_neg (h1side x y h).1, if_neg (h1side x y h).2] at hmap
        exact hmap
      intro p q hpq
      obtain ⟨hne, hpq', h' | h' | h'⟩ := hedge p q hpq
      · left
        rcases hab_cases p q h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [if_pos hs0a, if_neg hs0b]
        · simp only [if_pos hs0a, if_neg hs0b]
      · left
        simp only [if_pos (h0side p q h').1, if_pos (h0side p q h').2]
      · right
        simp only [if_neg (h1side p q h').1, if_neg (h1side p q h').2]
        rw [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_erase]
        exact ⟨⟨hne, h'⟩, hpq'⟩
  obtain ⟨P, hP, hPcard⟩ := p1_linear_forest_cover E
    (fun x y h => (hEadj x y h).ne) hdegE hbrE
  have hle : fromEdgeSet (E : Set (Sym2 V)) ≤ G := by
    intro p q h
    rw [fromEdgeSet_adj] at h
    exact hEadj p q (Finset.mem_coe.mp h.1)
  have hpc : G.pathCoverNumber ≤ P.card := by
    unfold SimpleGraph.pathCoverNumber
    exact Nat.sInf_le ⟨P, rfl, r2_isPathCover_mono hle hP⟩
  have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  omega


/-- Corollary BLG: `p + n + 1 ≤ 2 f` for every connected bipartite graph on at least two vertices
having a maximum induced forest whose outside neighbourhoods are in the block class. -/
private lemma k2_forest_class {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 1 < Fintype.card V) (hbip : G.IsBipartite)
    (U : Finset V) (hU : (G.induce (U : Set V)).IsAcyclic)
    (hUc : U.card = G.largestInducedForestSize) (h2 : H2) :
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize := by
  classical
  obtain ⟨col⟩ := hbip
  exact k2_bipartite_core G hconn hn (fun z => col z) (fun u w h => col.valid h) U hU hUc h2

end

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1.H1 := by
  intro _ h2 V _ _ G hn hconn h2c hbip hscat
  obtain ⟨U, hU, hUc⟩ := ncvr_exists_acyclic_card_eq G
  exact k2_forest_class G hconn (by omega) hbip U hU hUc h2

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3
