import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1
-- Credit: @UrielSC26

/-! A graph with `ν = 3` has a reducible triangle: a triangle `T` and two edges that meet every
triangle sharing an edge with `T`.

Assume no triangle is reducible and there are no four pairwise edge-disjoint triangles.
* `force_or_block`: every triangle `a b c` either has three distinct further apexes `x`, `y`, `z`
  on its edges `ab`, `ac`, `bc` (a `Force`), or all its apexes lie in two vertices adjacent to
  `a`, `b`, `c` (a `Blk`, which spans a `K5`).
* `outer_apex`, `outer_two`: in a `Force` every triangle on `ax` or `bx` stays inside
  `a b c x y z`, and `x` is adjacent to two of `c`, `y`, `z`.
* `force_false`: the same for `y` and `z` yields four edge-disjoint triangles. So no `Force`.
* `block_false`: if every triangle sits in a closed `K5`, three edge-disjoint triangles force a
  fourth.
So there are no three pairwise edge-disjoint triangles (`three_false`), against `ν = 3`.

The argument is stated on vertices: `Tri` for triangles, `Two` for two triples sharing an edge;
`noFour_of` and `irr_of` translate from the definitions of the problem. -/

open TuzaConjecture

namespace TuzaAux

section finset

variable {V : Type} [DecidableEq V]

lemma two_of {t : Finset V} {p q r : V} (h : 2 ≤ (t ∩ {p, q, r}).card) :
    (p ∈ t ∧ q ∈ t) ∨ (p ∈ t ∧ r ∈ t) ∨ (q ∈ t ∧ r ∈ t) := by
  by_contra hc
  simp only [not_or, not_and] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have : (t ∩ {p, q, r}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu w hw => ?_
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with ⟨hut, rfl | rfl | rfl⟩ <;> rcases hw with ⟨hwt, rfl | rfl | rfl⟩ <;>
      first
      | rfl
      | exact absurd hwt (c1 hut)
      | exact absurd hut (c1 hwt)
      | exact absurd hwt (c2 hut)
      | exact absurd hut (c2 hwt)
      | exact absurd hwt (c3 hut)
      | exact absurd hut (c3 hwt)
  omega

lemma eq3 {t : Finset V} (ht : t.card = 3) {p q r : V} (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : t = {p, q, r} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · rw [ht, Finset.card_eq_three.mpr ⟨p, q, r, pq, pr, qr, rfl⟩]

lemma sh_of_mem {t t' : Finset V} {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hp' : p ∈ t')
    (hq' : q ∈ t') (hne : p ≠ q) : 2 ≤ (t ∩ t').card := by
  have hsub : ({p, q} : Finset V) ⊆ t ∩ t' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hp, hp'⟩
    · exact Finset.mem_inter.2 ⟨hq, hq'⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

lemma third {t : Finset V} (ht : t.card = 3) {p q : V} (pq : p ≠ q) :
    ∃ x ∈ t, x ≠ p ∧ x ≠ q := by
  by_contra hno
  have hsub : t ⊆ {p, q} := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hy'
    simp only [not_or] at hy'
    exact hno ⟨y, hy, hy'.1, hy'.2⟩
  have := Finset.card_le_card hsub
  rw [ht, Finset.card_pair pq] at this
  omega

end finset

section basics

variable {V : Type}

lemma adj_of {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) {u w : V} (hu : u ∈ t)
    (hw : w ∈ t) (hne : u ≠ w) : G.Adj u w :=
  ht.1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) hne

lemma mem2 (u w : V) (t : Finset V) : (∀ x ∈ s(u, w), x ∈ t) ↔ u ∈ t ∧ w ∈ t := by
  simp [Sym2.mem_iff]

variable [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

end basics

end TuzaAux

namespace TuzaNu3

section vertex

variable {V : Type}

/-- `p` is one of `a`, `b`, `c`. -/
def In3 (p a b c : V) : Prop := p = a ∨ p = b ∨ p = c

/-- Two of `u`, `v`, `s` are among `a`, `b`, `c`: as triangles, the triples share an edge. -/
def Two (u v s a b c : V) : Prop :=
  (In3 u a b c ∧ In3 v a b c) ∨ (In3 u a b c ∧ In3 s a b c) ∨ (In3 v a b c ∧ In3 s a b c)

/-- `a`, `b`, `c` span a triangle of `G`. -/
abbrev Tri (G : SimpleGraph V) (a b c : V) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- No four pairwise edge-disjoint triangles. -/
def NoFour (G : SimpleGraph V) : Prop :=
  ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : V,
    Tri G a1 b1 c1 → Tri G a2 b2 c2 → Tri G a3 b3 c3 → Tri G a4 b4 c4 →
    ¬Two a1 b1 c1 a2 b2 c2 → ¬Two a1 b1 c1 a3 b3 c3 → ¬Two a1 b1 c1 a4 b4 c4 →
    ¬Two a2 b2 c2 a3 b3 c3 → ¬Two a2 b2 c2 a4 b4 c4 → ¬Two a3 b3 c3 a4 b4 c4 → False

/-- No reducible triangle: for a triangle `a b c` and edges `p1 q1`, `p2 q2` there is a triangle on
`ab`, `ac` or `bc` (third vertex `s`) containing neither edge. -/
def Irr (G : SimpleGraph V) : Prop :=
  ∀ a b c p1 q1 p2 q2 : V, Tri G a b c → G.Adj p1 q1 → G.Adj p2 q2 →
    ∃ s, (G.Adj a s ∧ G.Adj b s ∧ ¬(In3 p1 a b s ∧ In3 q1 a b s) ∧ ¬(In3 p2 a b s ∧ In3 q2 a b s)) ∨
      (G.Adj a s ∧ G.Adj c s ∧ ¬(In3 p1 a c s ∧ In3 q1 a c s) ∧ ¬(In3 p2 a c s ∧ In3 q2 a c s)) ∨
      (G.Adj b s ∧ G.Adj c s ∧ ¬(In3 p1 b c s ∧ In3 q1 b c s) ∧ ¬(In3 p2 b c s ∧ In3 q2 b c s))

/-- A triangle `a b c` with distinct further apexes `x` on `ab`, `y` on `ac`, `z` on `bc`. -/
def Force (G : SimpleGraph V) (a b c x y z : V) : Prop :=
  Tri G a b c ∧ Tri G a b x ∧ Tri G a c y ∧ Tri G b c z ∧
    x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Every vertex adjacent to two of `a`, `b`, `c` is one of two vertices `s`, `t` adjacent to all
three (or one of `a`, `b`, `c`). -/
def Blk (G : SimpleGraph V) (a b c : V) : Prop :=
  ∃ s t, s ≠ t ∧ G.Adj a s ∧ G.Adj b s ∧ G.Adj c s ∧ G.Adj a t ∧ G.Adj b t ∧ G.Adj c t ∧
    ∀ u, (G.Adj a u ∧ G.Adj b u) ∨ (G.Adj a u ∧ G.Adj c u) ∨ (G.Adj b u ∧ G.Adj c u) →
      u = a ∨ u = b ∨ u = c ∨ u = s ∨ u = t

variable {G : SimpleGraph V} {a b c x y z : V}

/-- The edge `ab` of a triangle `a b c` lies in a second triangle. -/
lemma second_apex (hI : Irr G) {a b c : V} (h : Tri G a b c) :
    ∃ s, s ≠ c ∧ G.Adj a s ∧ G.Adj b s := by
  obtain ⟨s, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    hI a b c a c b c h h.2.1 h.2.2
  · unfold In3 at h3 h4
    exact ⟨s, by grind, h1, h2⟩
  · unfold In3 at h3 h4
    grind
  · unfold In3 at h3 h4
    grind

lemma force_swap (hF : Force G a b c x y z) : Force G b a c x z y := by
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, t2, t3, hxc, hyb, hza, hxy, hxz, hyz⟩ := hF
  exact ⟨⟨hab.symm, hbc, hac⟩, ⟨hab.symm, hbx, hax⟩, t3, t2, hxc, hza, hyb, hxz, hxy, hyz.symm⟩

lemma force_rot (hF : Force G a b c x y z) : Force G a c b y x z := by
  obtain ⟨⟨hab, hac, hbc⟩, t1, t2, ⟨-, hbz, hcz⟩, hxc, hyb, hza, hxy, hxz, hyz⟩ := hF
  exact ⟨⟨hac, hab, hbc.symm⟩, t2, t1, ⟨hbc.symm, hcz, hbz⟩, hyb, hxc, hza, hxy.symm, hyz, hxz⟩

lemma force_z (hF : Force G a b c x y z) : Force G b c a z x y := by
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, ⟨-, hay, hcy⟩, t3, hxc, hyb, hza, hxy, hxz, hyz⟩ := hF
  exact ⟨⟨hbc, hab.symm, hac.symm⟩, t3, ⟨hab.symm, hbx, hax⟩, ⟨hac.symm, hcy, hay⟩, hza, hxc, hyb,
    hxz.symm, hyz.symm, hxy⟩

/-- In a `Force` the triangles `a b x`, `a c y`, `b c z` form a maximum packing: every triangle
shares an edge with one of them. -/
lemma share (hN : NoFour G) (hF : Force G a b c x y z) {u v s : V} (ht : Tri G u v s) :
    Two u v s a b x ∨ Two u v s a c y ∨ Two u v s b c z := by
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, ⟨-, hay, hcy⟩, ⟨-, hbz, hcz⟩, hxc, hyb, hza, hxy, hxz,
    hyz⟩ := hF
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  have nax := G.ne_of_adj hax
  have nbx := G.ne_of_adj hbx
  have nay := G.ne_of_adj hay
  have ncy := G.ne_of_adj hcy
  have nbz := G.ne_of_adj hbz
  have ncz := G.ne_of_adj hcz
  by_contra hcon
  refine hN u v s a b x a c y b c z ht ⟨hab, hax, hbx⟩ ⟨hac, hay, hcy⟩ ⟨hbc, hbz, hcz⟩
    (fun h => hcon (Or.inl h)) (fun h => hcon (Or.inr (Or.inl h)))
    (fun h => hcon (Or.inr (Or.inr h))) ?_ ?_ ?_ <;> (unfold Two In3; grind)

/-- In a `Force` every triangle on the edge `ax` has its third vertex among `b`, `c`, `y`, `z`. -/
lemma outer_apex (hN : NoFour G) (hI : Irr G) (hF : Force G a b c x y z) {w : V}
    (haw : G.Adj a w) (hxw : G.Adj x w) : w = b ∨ w = c ∨ w = y ∨ w = z := by
  have hF' := hF
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, ⟨-, hay, hcy⟩, ⟨-, hbz, hcz⟩, hxc, hyb, hza, hxy, hxz,
    hyz⟩ := hF
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  have nax := G.ne_of_adj hax
  have nbx := G.ne_of_adj hbx
  have nay := G.ne_of_adj hay
  have ncy := G.ne_of_adj hcy
  have nbz := G.ne_of_adj hbz
  have ncz := G.ne_of_adj hcz
  have naw := G.ne_of_adj haw
  have nxw := G.ne_of_adj hxw
  by_contra hw
  have nwb : w ≠ b := fun h => hw (Or.inl h)
  have nwc : w ≠ c := fun h => hw (Or.inr (Or.inl h))
  have nwy : w ≠ y := fun h => hw (Or.inr (Or.inr (Or.inl h)))
  have nwz : w ≠ z := fun h => hw (Or.inr (Or.inr (Or.inr h)))
  -- the edge `xw` lies in a second triangle, which can only be `x w b`
  have hwb : G.Adj w b := by
    obtain ⟨s, hsa, hxs, hws⟩ := second_apex hI (a := x) (b := w) (c := a) ⟨hxw, hax.symm, haw.symm⟩
    have hsh := share hN hF' (u := x) (v := w) (s := s) ⟨hxw, hxs, hws⟩
    have nxs := G.ne_of_adj hxs
    have nws := G.ne_of_adj hws
    unfold Two In3 at hsh
    grind
  have hbw := hwb.symm
  -- a triangle around `a x w` avoiding `ax` and `bw` is `a w c` or `a w y`
  have hW2 : G.Adj w c ∨ G.Adj w y := by
    obtain ⟨s, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
      hI a x w a x b w ⟨hax, haw, hxw⟩ hax hbw
    · unfold In3 at h3 h4
      grind
    · have hsh := share hN hF' (u := a) (v := w) (s := s) ⟨haw, h1, h2⟩
      have nas := G.ne_of_adj h1
      have nws := G.ne_of_adj h2
      unfold In3 at h3 h4
      unfold Two In3 at hsh
      grind
    · have hsh := share hN hF' (u := x) (v := w) (s := s) ⟨hxw, h1, h2⟩
      have nxs := G.ne_of_adj h1
      have nws := G.ne_of_adj h2
      unfold In3 at h3 h4
      unfold Two In3 at hsh
      grind
  -- a triangle around `b x w` avoiding `bx` and `aw` is `b w c` or `b w z`
  have hW3 : G.Adj w c ∨ G.Adj w z := by
    obtain ⟨s, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
      hI b x w b x a w ⟨hbx, hbw, hxw⟩ hbx haw
    · unfold In3 at h3 h4
      grind
    · have hsh := share hN hF' (u := b) (v := w) (s := s) ⟨hbw, h1, h2⟩
      have nbs := G.ne_of_adj h1
      have nws := G.ne_of_adj h2
      unfold In3 at h3 h4
      unfold Two In3 at hsh
      grind
    · have hsh := share hN hF' (u := x) (v := w) (s := s) ⟨hxw, h1, h2⟩
      have nxs := G.ne_of_adj h1
      have nws := G.ne_of_adj h2
      unfold In3 at h3 h4
      unfold Two In3 at hsh
      grind
  -- `w` is not adjacent to `c`
  have hncw : ¬G.Adj w c := by
    intro hwc
    have hyw : G.Adj y w := by
      obtain ⟨u, huc, hau, hyu⟩ := second_apex hI (a := a) (b := y) (c := c) ⟨hay, hac, hcy.symm⟩
      by_contra hnyw
      have nuw : u ≠ w := fun h => hnyw (h ▸ hyu)
      have nau := G.ne_of_adj hau
      have nyu := G.ne_of_adj hyu
      refine hN b x w a c w b c z a y u ⟨hbx, hbw, hxw⟩ ⟨hac, haw, hwc.symm⟩ ⟨hbc, hbz, hcz⟩
        ⟨hay, hau, hyu⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
    have hzw : G.Adj z w := by
      obtain ⟨v, hvc, hbv, hzv⟩ := second_apex hI (a := b) (b := z) (c := c) ⟨hbz, hbc, hcz.symm⟩
      by_contra hnzw
      have nvw : v ≠ w := fun h => hnzw (h ▸ hzv)
      have nbv := G.ne_of_adj hbv
      have nzv := G.ne_of_adj hzv
      refine hN a x w b c w a c y b z v ⟨hax, haw, hxw⟩ ⟨hbc, hbw, hwc.symm⟩ ⟨hac, hay, hcy⟩
        ⟨hbz, hbv, hzv⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
    refine hN a x w b z w c y w a b c ⟨hax, haw, hxw⟩ ⟨hbz, hbw, hzw⟩ ⟨hcy, hwc.symm, hyw⟩
      ⟨hab, hac, hbc⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
  have hwy : G.Adj w y := hW2.resolve_left hncw
  have hwz : G.Adj w z := hW3.resolve_left hncw
  obtain ⟨u, hua, hcu, hyu⟩ := second_apex hI (a := c) (b := y) (c := a) ⟨hcy, hac.symm, hay.symm⟩
  have nuw : u ≠ w := fun h => hncw (h ▸ hcu).symm
  have ncu := G.ne_of_adj hcu
  have nyu := G.ne_of_adj hyu
  refine hN a y w b z w a b x c y u ⟨hay, haw, hwy.symm⟩ ⟨hbz, hbw, hwz.symm⟩ ⟨hab, hax, hbx⟩
    ⟨hcy, hcu, hyu⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)

/-- In a `Force` the outer vertex `x` is adjacent to at least two of `c`, `y`, `z`. -/
lemma outer_two (hN : NoFour G) (hI : Irr G) (hF : Force G a b c x y z) :
    (G.Adj x c ∧ G.Adj x y) ∨ (G.Adj x c ∧ G.Adj x z) ∨ (G.Adj x y ∧ G.Adj x z) := by
  have Wa : ∀ w, G.Adj a w → G.Adj x w → w = b ∨ w = c ∨ w = y ∨ w = z :=
    fun w h1 h2 => outer_apex hN hI hF h1 h2
  have Wb : ∀ w, G.Adj b w → G.Adj x w → w = a ∨ w = c ∨ w = z ∨ w = y :=
    fun w h1 h2 => outer_apex hN hI (force_swap hF) h1 h2
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, ⟨-, hay, hcy⟩, ⟨-, hbz, hcz⟩, hxc, hyb, hza, hxy, hxz,
    hyz⟩ := hF
  have nab := G.ne_of_adj hab
  have nax := G.ne_of_adj hax
  have nbx := G.ne_of_adj hbx
  -- some further triangle on `ax`
  have h0 : G.Adj x c ∨ G.Adj x y ∨ G.Adj x z := by
    obtain ⟨s, hsb, has, hxs⟩ := second_apex hI (a := a) (b := x) (c := b) ⟨hax, hab, hbx.symm⟩
    have := Wa s has hxs
    grind
  have key : ∀ p : V, G.Adj x p → (p = c ∨ p = y ∨ p = z) →
      ∃ s, G.Adj x s ∧ s ≠ p ∧ (s = c ∨ s = y ∨ s = z) := by
    intro p hxp hp
    obtain ⟨s, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
      hI a b x a b x p ⟨hab, hax, hbx⟩ hab hxp
    · unfold In3 at h3 h4
      grind
    · have := Wa s h1 h2
      unfold In3 at h3 h4
      exact ⟨s, h2, by grind, by grind⟩
    · have := Wb s h1 h2
      unfold In3 at h3 h4
      exact ⟨s, h2, by grind, by grind⟩
  rcases h0 with h | h | h
  · obtain ⟨s, hs, hsp, hs'⟩ := key c h (Or.inl rfl)
    grind
  · obtain ⟨s, hs, hsp, hs'⟩ := key y h (Or.inr (Or.inl rfl))
    grind
  · obtain ⟨s, hs, hsp, hs'⟩ := key z h (Or.inr (Or.inr rfl))
    grind

/-- No `Force` exists when no triangle is reducible and there is no packing of four. -/
theorem force_false (hN : NoFour G) (hI : Irr G) (hF : Force G a b c x y z) : False := by
  have Ox := outer_two hN hI hF
  have Oy := outer_two hN hI (force_rot hF)
  have Oz := outer_two hN hI (force_z hF)
  obtain ⟨⟨hab, hac, hbc⟩, ⟨-, hax, hbx⟩, ⟨-, hay, hcy⟩, ⟨-, hbz, hcz⟩, hxc, hyb, hza, hxy, hxz,
    hyz⟩ := hF
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  have nax := G.ne_of_adj hax
  have nbx := G.ne_of_adj hbx
  have nay := G.ne_of_adj hay
  have ncy := G.ne_of_adj hcy
  have nbz := G.ne_of_adj hbz
  have ncz := G.ne_of_adj hcz
  rw [G.adj_comm y x] at Oy
  rw [G.adj_comm z x, G.adj_comm z y] at Oz
  have P1 : G.Adj x y → G.Adj x z → G.Adj y z → False := by
    intro e1 e2 e3
    refine hN a b x a c y b c z x y z ⟨hab, hax, hbx⟩ ⟨hac, hay, hcy⟩ ⟨hbc, hbz, hcz⟩
      ⟨e1, e2, e3⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
  have P2 : G.Adj x y → G.Adj x z → G.Adj y b → G.Adj z a → False := by
    intro e1 e2 q r
    refine hN b x y a x z a c y b c z ⟨hbx, q.symm, e1⟩ ⟨hax, r.symm, e2⟩ ⟨hac, hay, hcy⟩
      ⟨hbc, hbz, hcz⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
  have P3 : G.Adj x y → G.Adj y z → G.Adj x c → G.Adj z a → False := by
    intro e1 e3 p r
    refine hN c x y a y z a b x b c z ⟨p.symm, hcy, e1⟩ ⟨hay, r.symm, e3⟩ ⟨hab, hax, hbx⟩
      ⟨hbc, hbz, hcz⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
  have P4 : G.Adj x z → G.Adj y z → G.Adj x c → G.Adj y b → False := by
    intro e2 e3 p q
    refine hN c x z b y z a b x a c y ⟨p.symm, hcz, e2⟩ ⟨q.symm, hbz, e3⟩ ⟨hab, hax, hbx⟩
      ⟨hac, hay, hcy⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> (unfold Two In3; grind)
  grind

/-- Every triangle is the centre of a `Force` or a `Blk`. -/
lemma force_or_block (hI : Irr G) {a b c : V} (h : Tri G a b c) :
    (∃ x y z, Force G a b c x y z) ∨ Blk G a b c := by
  by_cases hforce : ∃ x y z, Force G a b c x y z
  · exact Or.inl hforce
  right
  obtain ⟨hab, hac, hbc⟩ := h
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  -- the three edges have no system of distinct apexes
  have noSDR : ∀ x y z, G.Adj a x → G.Adj b x → x ≠ c → G.Adj a y → G.Adj c y → y ≠ b →
      G.Adj b z → G.Adj c z → z ≠ a → x = y ∨ x = z ∨ y = z := by
    intro x y z hax hbx hxc hay hcy hyb hbz hcz hza
    by_contra hne
    exact hforce ⟨x, y, z, ⟨hab, hac, hbc⟩, ⟨hab, hax, hbx⟩, ⟨hac, hay, hcy⟩, ⟨hbc, hbz, hcz⟩,
      hxc, hyb, hza, by grind, by grind, by grind⟩
  obtain ⟨x1, hx1c, hax1, hbx1⟩ := second_apex hI (a := a) (b := b) (c := c) ⟨hab, hac, hbc⟩
  obtain ⟨y1, hy1b, hay1, hcy1⟩ := second_apex hI (a := a) (b := c) (c := b) ⟨hac, hab, hbc.symm⟩
  obtain ⟨z1, hz1a, hbz1, hcz1⟩ :=
    second_apex hI (a := b) (b := c) (c := a) ⟨hbc, hab.symm, hac.symm⟩
  -- a vertex adjacent to `a`, `b`, `c`
  obtain ⟨s, has, hbs, hcs⟩ : ∃ s, G.Adj a s ∧ G.Adj b s ∧ G.Adj c s := by
    rcases noSDR x1 y1 z1 hax1 hbx1 hx1c hay1 hcy1 hy1b hbz1 hcz1 hz1a with h | h | h
    · exact ⟨x1, hax1, hbx1, h ▸ hcy1⟩
    · exact ⟨x1, hax1, hbx1, h ▸ hcz1⟩
    · exact ⟨y1, hay1, h ▸ hbz1, hcy1⟩
  have nas := G.ne_of_adj has
  have nbs := G.ne_of_adj hbs
  have ncs := G.ne_of_adj hcs
  -- a second one
  obtain ⟨t, hts, hat, hbt, hct⟩ : ∃ t, t ≠ s ∧ G.Adj a t ∧ G.Adj b t ∧ G.Adj c t := by
    obtain ⟨u1, ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩ :=
      hI a b c a b c s ⟨hab, hac, hbc⟩ hab hcs
    · unfold In3 at k3 k4
      grind
    · unfold In3 at k3 k4
      obtain ⟨u2, ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩⟩ :=
        hI a b c a c b s ⟨hab, hac, hbc⟩ hac hbs
      · unfold In3 at l3 l4
        have := noSDR u2 u1 s l1 l2 (by grind) k1 k2 (by grind) hbs hcs (by grind)
        exact ⟨u1, by grind, k1, by grind, k2⟩
      · unfold In3 at l3 l4
        grind
      · unfold In3 at l3 l4
        have := noSDR s u1 u2 has hbs (by grind) k1 k2 (by grind) l1 l2 (by grind)
        exact ⟨u1, by grind, k1, by grind, k2⟩
    · unfold In3 at k3 k4
      obtain ⟨u3, ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩⟩ :=
        hI a b c b c a s ⟨hab, hac, hbc⟩ hbc has
      · unfold In3 at l3 l4
        have := noSDR u3 s u1 l1 l2 (by grind) has hcs (by grind) k1 k2 (by grind)
        exact ⟨u1, by grind, by grind, k1, k2⟩
      · unfold In3 at l3 l4
        have := noSDR s u3 u1 has hbs (by grind) l1 l2 (by grind) k1 k2 (by grind)
        exact ⟨u1, by grind, by grind, k1, k2⟩
      · unfold In3 at l3 l4
        grind
  have nat := G.ne_of_adj hat
  have nbt := G.ne_of_adj hbt
  have nct := G.ne_of_adj hct
  refine ⟨s, t, hts.symm, has, hbs, hcs, hat, hbt, hct, ?_⟩
  intro u hu
  by_contra hne
  rcases hu with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have := noSDR u s t g1 g2 (by grind) has hcs (by grind) hbt hct (by grind)
    grind
  · have := noSDR s u t has hbs (by grind) g1 g2 (by grind) hbt hct (by grind)
    grind
  · have := noSDR s t u has hbs (by grind) hat hct (by grind) g1 g2 (by grind)
    grind

/-- `p` is one of `a`, `b`, `c`, `s`, `t`. -/
def In5 (p a b c s t : V) : Prop := p = a ∨ p = b ∨ p = c ∨ p = s ∨ p = t

lemma two_symm {u v s a b c : V} (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s)
    (h : Two u v s a b c) : Two a b c u v s := by
  unfold Two In3 at h ⊢
  grind

/-- When every triangle is a `Blk`: if `h1`, `h2` are two common neighbours of `u`, `v` besides
`g`, then every common neighbour of `u`, `v` is `g`, `h1` or `h2`. -/
lemma block_closed (hB : ∀ a b c, Tri G a b c → Blk G a b c) {u v g h1 h2 : V}
    (ht : Tri G u v g) (hu1 : G.Adj u h1) (hv1 : G.Adj v h1) (hu2 : G.Adj u h2)
    (hv2 : G.Adj v h2) (h12 : h1 ≠ h2) (h1g : h1 ≠ g) (h2g : h2 ≠ g) {w : V}
    (hw1 : G.Adj u w) (hw2 : G.Adj v w) : w = g ∨ w = h1 ∨ w = h2 := by
  obtain ⟨s, t, hst, -, -, -, -, -, -, hcl⟩ := hB u v g ht
  have e1 := hcl h1 (Or.inl ⟨hu1, hv1⟩)
  have e2 := hcl h2 (Or.inl ⟨hu2, hv2⟩)
  have e3 := hcl w (Or.inl ⟨hw1, hw2⟩)
  have n1 := G.ne_of_adj hu1
  have n2 := G.ne_of_adj hv1
  have n3 := G.ne_of_adj hu2
  have n4 := G.ne_of_adj hv2
  have n5 := G.ne_of_adj hw1
  have n6 := G.ne_of_adj hw2
  grind

/-- When every triangle is a `Blk`, two vertices adjacent to all of a triangle are adjacent. -/
lemma block_adj (hB : ∀ a b c, Tri G a b c → Blk G a b c) {a b c s t : V} (h : Tri G a b c)
    (has : G.Adj a s) (hbs : G.Adj b s) (hcs : G.Adj c s) (hat : G.Adj a t) (hbt : G.Adj b t)
    (hct : G.Adj c t) (hst : s ≠ t) : G.Adj s t := by
  obtain ⟨s', t', hst', -, -, hss', -, -, hst'', hcl⟩ := hB a b s ⟨h.1, has, hbs⟩
  have e1 := hcl c (Or.inl ⟨h.2.1, h.2.2⟩)
  have e2 := hcl t (Or.inl ⟨hat, hbt⟩)
  have n1 := G.ne_of_adj h.2.1
  have n2 := G.ne_of_adj h.2.2
  have n3 := G.ne_of_adj hcs
  have n4 := G.ne_of_adj hat
  have n5 := G.ne_of_adj hbt
  have n6 := G.ne_of_adj hct
  grind

/-- `a b c s t` span a `K5` that is closed under common neighbours of pairs of its vertices. -/
def Blk5 (G : SimpleGraph V) (a b c s t : V) : Prop :=
  (∀ p q, In5 p a b c s t → In5 q a b c s t → p ≠ q → G.Adj p q) ∧
    (∀ u v w, In5 u a b c s t → In5 v a b c s t → u ≠ v → G.Adj u w → G.Adj v w →
      In5 w a b c s t) ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ s ∧ a ≠ t ∧ b ≠ c ∧ b ≠ s ∧ b ≠ t ∧ c ≠ s ∧ c ≠ t ∧ s ≠ t

/-- When every triangle is a `Blk`, each triangle spans a closed `K5` with two more vertices. -/
lemma blk5_of (hB : ∀ a b c, Tri G a b c → Blk G a b c) {a b c : V} (h1 : Tri G a b c) :
    ∃ s t, Blk5 G a b c s t := by
  obtain ⟨s, t, hst, has, hbs, hcs, hat, hbt, hct, -⟩ := hB a b c h1
  have hstA : G.Adj s t := block_adj hB h1 has hbs hcs hat hbt hct hst
  obtain ⟨hab, hac, hbc⟩ := h1
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hsa := has.symm
  have hsb := hbs.symm
  have hsc := hcs.symm
  have hta := hat.symm
  have htb := hbt.symm
  have htc := hct.symm
  have htsA := hstA.symm
  have nab := G.ne_of_adj hab
  have nac := G.ne_of_adj hac
  have nbc := G.ne_of_adj hbc
  have nas := G.ne_of_adj has
  have nbs := G.ne_of_adj hbs
  have ncs := G.ne_of_adj hcs
  have nat := G.ne_of_adj hat
  have nbt := G.ne_of_adj hbt
  have nct := G.ne_of_adj hct
  -- common neighbours of each of the ten pairs
  have cab : ∀ w, G.Adj a w → G.Adj b w → w = c ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hab, hac, hbc⟩ has hbs hat hbt hst ncs.symm nct.symm p q
  have cac : ∀ w, G.Adj a w → G.Adj c w → w = b ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hac, hab, hcb⟩ has hcs hat hct hst nbs.symm nbt.symm p q
  have cbc : ∀ w, G.Adj b w → G.Adj c w → w = a ∨ w = s ∨ w = t := fun w p q =>
    block_closed hB ⟨hbc, hba, hca⟩ hbs hcs hbt hct hst nas.symm nat.symm p q
  have cas : ∀ w, G.Adj a w → G.Adj s w → w = b ∨ w = c ∨ w = t := fun w p q =>
    block_closed hB ⟨has, hab, hsb⟩ hac hsc hat hstA nct nbc.symm nbt.symm p q
  have cbs : ∀ w, G.Adj b w → G.Adj s w → w = a ∨ w = c ∨ w = t := fun w p q =>
    block_closed hB ⟨hbs, hba, hsa⟩ hbc hsc hbt hstA nct nac.symm nat.symm p q
  have ccs : ∀ w, G.Adj c w → G.Adj s w → w = a ∨ w = b ∨ w = t := fun w p q =>
    block_closed hB ⟨hcs, hca, hsa⟩ hcb hsb hct hstA nbt nab.symm nat.symm p q
  have cat : ∀ w, G.Adj a w → G.Adj t w → w = b ∨ w = c ∨ w = s := fun w p q =>
    block_closed hB ⟨hat, hab, htb⟩ hac htc has htsA ncs nbc.symm nbs.symm p q
  have cbt : ∀ w, G.Adj b w → G.Adj t w → w = a ∨ w = c ∨ w = s := fun w p q =>
    block_closed hB ⟨hbt, hba, hta⟩ hbc htc hbs htsA ncs nac.symm nas.symm p q
  have cct : ∀ w, G.Adj c w → G.Adj t w → w = a ∨ w = b ∨ w = s := fun w p q =>
    block_closed hB ⟨hct, hca, hta⟩ hcb htb hcs htsA nbs nab.symm nas.symm p q
  have cst : ∀ w, G.Adj s w → G.Adj t w → w = a ∨ w = b ∨ w = c := fun w p q =>
    block_closed hB ⟨hstA, hsa, hta⟩ hsb htb hsc htc nbc nab.symm nac.symm p q
  refine ⟨s, t, ?_, ?_, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, hst⟩
  · intro p q hp hq hpq
    unfold In5 at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hpq
      | assumption
  · intro u v w hu hv huv p q
    unfold In5 at hu hv ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      grind

/-- A triangle edge-disjoint from `a b c` with two vertices in the block lies in the block and
contains `s` and `t`. -/
lemma blk5_key {a b c s t : V} (h5 : Blk5 G a b c s t) {p1 p2 p3 : V} (hp : Tri G p1 p2 p3)
    (hd : ¬Two a b c p1 p2 p3)
    (hin : (In5 p1 a b c s t ∧ In5 p2 a b c s t) ∨ (In5 p1 a b c s t ∧ In5 p3 a b c s t) ∨
      (In5 p2 a b c s t ∧ In5 p3 a b c s t)) :
    (In5 p1 a b c s t ∧ In5 p2 a b c s t ∧ In5 p3 a b c s t) ∧
      In3 s p1 p2 p3 ∧ In3 t p1 p2 p3 := by
  obtain ⟨-, closed, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, nst⟩ := h5
  obtain ⟨q12, q13, q23⟩ := hp
  have m12 := G.ne_of_adj q12
  have m13 := G.ne_of_adj q13
  have m23 := G.ne_of_adj q23
  have i1 : In5 p1 a b c s t := by
    rcases hin with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact g1
    · exact g1
    · exact closed p2 p3 p1 g1 g2 m23 q12.symm q13.symm
  have i2 : In5 p2 a b c s t := by
    rcases hin with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact g2
    · exact closed p1 p3 p2 g1 g2 m13 q12 q23.symm
    · exact g1
  have i3 : In5 p3 a b c s t := by
    rcases hin with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact closed p1 p2 p3 g1 g2 m12 q13 q23
    · exact g2
    · exact g2
  refine ⟨⟨i1, i2, i3⟩, ?_⟩
  unfold Two In3 at hd
  unfold In5 at i1 i2 i3
  unfold In3
  grind

/-- If all common neighbours of two block vertices `u`, `v` lie in `m1 m2 m3`, these three are
block vertices. -/
lemma blk5_meet {a b c s t : V} (h5 : Blk5 G a b c s t) {u v m1 m2 m3 : V}
    (hu : In5 u a b c s t) (hv : In5 v a b c s t)
    (hcl : ∀ w, G.Adj u w → G.Adj v w → w = m1 ∨ w = m2 ∨ w = m3) :
    In5 m1 a b c s t ∧ In5 m2 a b c s t ∧ In5 m3 a b c s t := by
  obtain ⟨k5, -, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, nst⟩ := h5
  have f : ∀ p, In5 p a b c s t → p = u ∨ p = v ∨ p = m1 ∨ p = m2 ∨ p = m3 := by
    intro p hp
    by_cases g1 : p = u
    · exact Or.inl g1
    by_cases g2 : p = v
    · exact Or.inr (Or.inl g2)
    exact Or.inr (Or.inr (hcl p (k5 u p hu hp (Ne.symm g1)) (k5 v p hv hp (Ne.symm g2))))
  have fa := f a (Or.inl rfl)
  have fb := f b (Or.inr (Or.inl rfl))
  have fc := f c (Or.inr (Or.inr (Or.inl rfl)))
  have fs := f s (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ft := f t (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  unfold In5
  refine ⟨?_, ?_, ?_⟩ <;> (by_contra hm; grind)

/-- The case of `block_false` in which the second triangle shares an edge with `a s t`. -/
lemma blk5_aux (hN : NoFour G) (hB : ∀ a b c, Tri G a b c → Blk G a b c) {a b c s t : V}
    (h1 : Tri G a b c) (h5 : Blk5 G a b c s t) {p1 p2 p3 q1 q2 q3 : V} (hp : Tri G p1 p2 p3)
    (hq : Tri G q1 q2 q3) (hap : ¬Two a b c p1 p2 p3) (haq : ¬Two a b c q1 q2 q3)
    (hpq : ¬Two p1 p2 p3 q1 q2 q3) (hpQ : Two p1 p2 p3 a s t) : False := by
  have hin : (In5 p1 a b c s t ∧ In5 p2 a b c s t) ∨ (In5 p1 a b c s t ∧ In5 p3 a b c s t) ∨
      (In5 p2 a b c s t ∧ In5 p3 a b c s t) := by
    unfold Two In3 at hpQ
    unfold In5
    grind
  obtain ⟨⟨ip1, ip2, ip3⟩, hps, hpt⟩ := blk5_key h5 hp hap hin
  -- at most one vertex of the third triangle lies in the block
  have hqB : ¬((In5 q1 a b c s t ∧ In5 q2 a b c s t) ∨ (In5 q1 a b c s t ∧ In5 q3 a b c s t) ∨
      (In5 q2 a b c s t ∧ In5 q3 a b c s t)) := by
    intro hin'
    obtain ⟨-, hqs, hqt⟩ := blk5_key h5 hq haq hin'
    have nst := h5.2.2.2.2.2.2.2.2.2.2.2
    apply hpq
    unfold In3 at hps hpt hqs hqt
    unfold Two In3
    grind
  obtain ⟨r12, r13, r23⟩ := hq
  have nq12 := G.ne_of_adj r12
  have nq13 := G.ne_of_adj r13
  have nq23 := G.ne_of_adj r23
  obtain ⟨s3, t3, hst3, f1s, f2s, f3s, f1t, f2t, f3t, -⟩ := hB q1 q2 q3 ⟨r12, r13, r23⟩
  have hs3t3 : G.Adj s3 t3 := block_adj hB ⟨r12, r13, r23⟩ f1s f2s f3s f1t f2t f3t hst3
  have n1s := G.ne_of_adj f1s
  have n2s := G.ne_of_adj f2s
  have n3s := G.ne_of_adj f3s
  have n1t := G.ne_of_adj f1t
  have n2t := G.ne_of_adj f2t
  have n3t := G.ne_of_adj f3t
  have c1s : ∀ w, G.Adj q1 w → G.Adj s3 w → w = q2 ∨ w = q3 ∨ w = t3 := fun w p q =>
    block_closed hB ⟨f1s, r12, f2s.symm⟩ r13 f3s.symm f1t hs3t3 n3t nq23.symm n2t.symm p q
  have c1t : ∀ w, G.Adj q1 w → G.Adj t3 w → w = q2 ∨ w = q3 ∨ w = s3 := fun w p q =>
    block_closed hB ⟨f1t, r12, f2t.symm⟩ r13 f3t.symm f1s hs3t3.symm n3s nq23.symm n2s.symm p q
  have cst3 : ∀ w, G.Adj s3 w → G.Adj t3 w → w = q1 ∨ w = q2 ∨ w = q3 := fun w p q =>
    block_closed hB ⟨hs3t3, f1s.symm, f1t.symm⟩ f2s.symm f2t.symm f3s.symm f3t.symm nq23
      nq12.symm nq13.symm p q
  -- at most one vertex of `q1 s3 t3` lies in the block
  have hQ1 : ¬(In5 q1 a b c s t ∧ In5 s3 a b c s t) := fun ⟨g1, g2⟩ =>
    hqB (Or.inl ⟨g1, (blk5_meet h5 g1 g2 c1s).1⟩)
  have hQ2 : ¬(In5 q1 a b c s t ∧ In5 t3 a b c s t) := fun ⟨g1, g2⟩ =>
    hqB (Or.inl ⟨g1, (blk5_meet h5 g1 g2 c1t).1⟩)
  have hQ3 : ¬(In5 s3 a b c s t ∧ In5 t3 a b c s t) := fun ⟨g1, g2⟩ =>
    hqB (Or.inl ⟨(blk5_meet h5 g1 g2 cst3).1, (blk5_meet h5 g1 g2 cst3).2.1⟩)
  obtain ⟨u12, u13, u23⟩ := hp
  have m12 := G.ne_of_adj u12
  have m13 := G.ne_of_adj u13
  have m23 := G.ne_of_adj u23
  obtain ⟨-, -, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, nst⟩ := h5
  unfold In5 at hQ1 hQ2 hQ3 ip1 ip2 ip3
  refine hN a b c p1 p2 p3 q1 q2 q3 q1 s3 t3 h1 ⟨u12, u13, u23⟩ ⟨r12, r13, r23⟩
    ⟨f1s, f1t, hs3t3⟩ hap haq ?_ hpq ?_ ?_ <;> (unfold Two In3; grind)

/-- If every triangle is a `Blk`, three pairwise edge-disjoint triangles yield a fourth. -/
lemma block_false (hN : NoFour G) (hB : ∀ a b c, Tri G a b c → Blk G a b c)
    {a b c d1 d2 d3 e1 e2 e3 : V} (h1 : Tri G a b c) (h2 : Tri G d1 d2 d3) (h3 : Tri G e1 e2 e3)
    (h12 : ¬Two a b c d1 d2 d3) (h13 : ¬Two a b c e1 e2 e3) (h23 : ¬Two d1 d2 d3 e1 e2 e3) :
    False := by
  obtain ⟨s, t, h5⟩ := blk5_of hB h1
  by_cases hd : Two d1 d2 d3 a s t
  · exact blk5_aux hN hB h1 h5 h2 h3 h12 h13 h23 hd
  by_cases he : Two e1 e2 e3 a s t
  · refine blk5_aux hN hB h1 h5 h3 h2 h13 h12 (fun h => h23 ?_) he
    exact two_symm (G.ne_of_adj h3.1) (G.ne_of_adj h3.2.1) (G.ne_of_adj h3.2.2) h
  obtain ⟨k5, -, nab, nac, nas, nat, nbc, nbs, nbt, ncs, nct, nst⟩ := h5
  have has : G.Adj a s := k5 a s (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) nas
  have hat : G.Adj a t := k5 a t (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) nat
  have hstA : G.Adj s t :=
    k5 s t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) nst
  refine hN a b c d1 d2 d3 e1 e2 e3 a s t h1 h2 h3 ⟨has, hat, hstA⟩ h12 h13 ?_ h23 hd he
  unfold Two In3
  grind

/-- No reducible triangle and no packing of four leave no room for a packing of three. -/
theorem three_false (hN : NoFour G) (hI : Irr G) {a1 b1 c1 a2 b2 c2 a3 b3 c3 : V}
    (h1 : Tri G a1 b1 c1) (h2 : Tri G a2 b2 c2) (h3 : Tri G a3 b3 c3)
    (h12 : ¬Two a1 b1 c1 a2 b2 c2) (h13 : ¬Two a1 b1 c1 a3 b3 c3)
    (h23 : ¬Two a2 b2 c2 a3 b3 c3) : False := by
  have hB : ∀ a b c, Tri G a b c → Blk G a b c := fun a b c h =>
    (force_or_block hI h).resolve_left fun ⟨_, _, _, hF⟩ => force_false hN hI hF
  exact block_false hN hB h1 h2 h3 h12 h13 h23

end vertex

section bridge

open TuzaAux

lemma inter_le_of_not_two {V : Type} [DecidableEq V] {a1 b1 c1 a2 b2 c2 : V}
    (h : ¬Two a1 b1 c1 a2 b2 c2) : (({a1, b1, c1} : Finset V) ∩ {a2, b2, c2}).card ≤ 1 := by
  by_contra hlt
  have h2 : 2 ≤ (({a2, b2, c2} : Finset V) ∩ {a1, b1, c1}).card := by
    rw [Finset.inter_comm]
    omega
  have h3 := two_of h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  exact h h3

lemma not_two_of_inter {V : Type} [DecidableEq V] {a1 b1 c1 a2 b2 c2 : V} (hab : a1 ≠ b1)
    (hac : a1 ≠ c1) (hbc : b1 ≠ c1)
    (h : (({a1, b1, c1} : Finset V) ∩ {a2, b2, c2}).card ≤ 1) : ¬Two a1 b1 c1 a2 b2 c2 := by
  intro hT
  have m : ∀ p : V, In3 p a2 b2 c2 → p ∈ ({a2, b2, c2} : Finset V) := by
    intro p hp
    unfold In3 at hp
    simpa using hp
  have m1 : a1 ∈ ({a1, b1, c1} : Finset V) := by simp
  have m2 : b1 ∈ ({a1, b1, c1} : Finset V) := by simp
  have m3 : c1 ∈ ({a1, b1, c1} : Finset V) := by simp
  unfold Two at hT
  rcases hT with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have := sh_of_mem m1 m2 (m _ g1) (m _ g2) hab
    omega
  · have := sh_of_mem m1 m3 (m _ g1) (m _ g2) hac
    omega
  · have := sh_of_mem m2 m3 (m _ g1) (m _ g2) hbc
    omega

/-- With `ν ≤ 3` there are no four pairwise edge-disjoint triangles. -/
lemma noFour_of {V : Type} [Fintype V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G ≤ 3) : NoFour G := by
  classical
  intro a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 t1 t2 t3 t4 d12 d13 d14 d23 d24 d34
  have T1 : G.IsNClique 3 {a1, b1, c1} := SimpleGraph.is3Clique_triple_iff.mpr t1
  have T2 : G.IsNClique 3 {a2, b2, c2} := SimpleGraph.is3Clique_triple_iff.mpr t2
  have T3 : G.IsNClique 3 {a3, b3, c3} := SimpleGraph.is3Clique_triple_iff.mpr t3
  have T4 : G.IsNClique 3 {a4, b4, c4} := SimpleGraph.is3Clique_triple_iff.mpr t4
  have i12 := inter_le_of_not_two d12
  have i13 := inter_le_of_not_two d13
  have i14 := inter_le_of_not_two d14
  have i23 := inter_le_of_not_two d23
  have i24 := inter_le_of_not_two d24
  have i34 := inter_le_of_not_two d34
  have ne : ∀ S S' : Finset V, G.IsNClique 3 S → (S ∩ S').card ≤ 1 → S ≠ S' := by
    intro S S' hS hi hEq
    have hc := hS.card_eq
    rw [← hEq, Finset.inter_self] at hi
    omega
  have n12 := ne _ _ T1 i12
  have n13 := ne _ _ T1 i13
  have n14 := ne _ _ T1 i14
  have n23 := ne _ _ T2 i23
  have n24 := ne _ _ T2 i24
  have n34 := ne _ _ T3 i34
  have hP : IsTrianglePacking G
      {({a1, b1, c1} : Finset V), {a2, b2, c2}, {a3, b3, c3}, {a4, b4, c4}} := by
    refine ⟨?_, fun u1 hu1 u2 hu2 hne => ?_⟩
    · intro S hS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact T1
      · exact T2
      · exact T3
      · exact T4
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rw [← Finset.coe_inter, Set.ncard_coe_finset]
      rcases hu1 with rfl | rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | assumption
        | (rw [Finset.inter_comm]; assumption)
  have hnm : ({a1, b1, c1} : Finset V) ∉
      ({({a2, b2, c2} : Finset V), {a3, b3, c3}, {a4, b4, c4}} : Set (Finset V)) := by
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with g | g | g
    · exact n12 g
    · exact n13 g
    · exact n14 g
  have hc : ({({a1, b1, c1} : Finset V), {a2, b2, c2}, {a3, b3, c3}, {a4, b4, c4}} :
      Set (Finset V)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem hnm (Set.toFinite _),
      Set.ncard_eq_three.mpr ⟨_, _, _, n23, n24, n34, rfl⟩]
  have := packing_le G hP
  omega

/-- The hypothesis that no triangle is reducible, restated on vertices. -/
lemma irr_of {V : Type} (G : SimpleGraph V)
    (hirr : ∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) : Irr G := by
  classical
  intro a b c p1 q1 p2 q2 h hpq1 hpq2
  obtain ⟨t, ht, hsh, hn1, hn2⟩ :=
    hirr {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr h) s(p1, q1) hpq1 s(p2, q2) hpq2
  rw [← Finset.coe_inter, Set.ncard_coe_finset] at hsh
  rw [mem2] at hn1 hn2
  have ct := ht.card_eq
  have key : ∀ u v : V, u ∈ t → v ∈ t → u ≠ v → ∃ s, G.Adj u s ∧ G.Adj v s ∧
      ¬(In3 p1 u v s ∧ In3 q1 u v s) ∧ ¬(In3 p2 u v s ∧ In3 q2 u v s) := by
    intro u v hu hv huv
    obtain ⟨s, hs, hsu, hsv⟩ := third ct huv
    have ht' : t = {u, v, s} := eq3 ct hu hv hs huv hsu.symm hsv.symm
    have mem : ∀ p : V, p ∈ t ↔ In3 p u v s := by
      intro p
      rw [ht']
      simp [In3]
    refine ⟨s, adj_of ht hu hs hsu.symm, adj_of ht hv hs hsv.symm, ?_, ?_⟩
    · rwa [← mem, ← mem]
    · rwa [← mem, ← mem]
  rcases two_of hsh with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · obtain ⟨s, k⟩ := key a b ha hb (G.ne_of_adj h.1)
    exact ⟨s, Or.inl k⟩
  · obtain ⟨s, k⟩ := key a c ha hc (G.ne_of_adj h.2.1)
    exact ⟨s, Or.inr (Or.inl k)⟩
  · obtain ⟨s, k⟩ := key b c hb hc (G.ne_of_adj h.2.2)
    exact ⟨s, Or.inr (Or.inr k)⟩

/-- A graph with `ν = 3` has a reducible triangle: two edges `e`, `f` meet every triangle sharing
an edge with some triangle `T`. -/
theorem exists_reducible {V : Type} [Fintype V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G = 3) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet,
      ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
        (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t) := by
  classical
  by_contra hno
  have hirr : ∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t) := by
    intro T hT e he f hf
    by_contra hcon
    refine hno ⟨T, hT, e, he, f, hf, fun t ht hsh => ?_⟩
    by_contra hcov
    exact hcon ⟨t, ht, hsh, fun h => hcov (Or.inl h), fun h => hcov (Or.inr h)⟩
  obtain ⟨P, hP, hPc⟩ := exists_packing G
  rw [hν] at hPc
  obtain ⟨S1, S2, S3, n12, n13, n23, rfl⟩ := Set.ncard_eq_three.mp hPc
  have T1 : G.IsNClique 3 S1 := hP.1 S1 (by simp)
  have T2 : G.IsNClique 3 S2 := hP.1 S2 (by simp)
  have T3 : G.IsNClique 3 S3 := hP.1 S3 (by simp)
  have i12 : (S1 ∩ S2).card ≤ 1 := by
    have := hP.2 S1 (by simp) S2 (by simp) n12
    rwa [← Finset.coe_inter, Set.ncard_coe_finset] at this
  have i13 : (S1 ∩ S3).card ≤ 1 := by
    have := hP.2 S1 (by simp) S3 (by simp) n13
    rwa [← Finset.coe_inter, Set.ncard_coe_finset] at this
  have i23 : (S2 ∩ S3).card ≤ 1 := by
    have := hP.2 S2 (by simp) S3 (by simp) n23
    rwa [← Finset.coe_inter, Set.ncard_coe_finset] at this
  obtain ⟨a1, b1, c1, hab1, hac1, hbc1, rfl⟩ := SimpleGraph.is3Clique_iff.mp T1
  obtain ⟨a2, b2, c2, hab2, hac2, hbc2, rfl⟩ := SimpleGraph.is3Clique_iff.mp T2
  obtain ⟨a3, b3, c3, hab3, hac3, hbc3, rfl⟩ := SimpleGraph.is3Clique_iff.mp T3
  exact three_false (noFour_of G hν.le) (irr_of G hirr) ⟨hab1, hac1, hbc1⟩ ⟨hab2, hac2, hbc2⟩
    ⟨hab3, hac3, hbc3⟩
    (not_two_of_inter (G.ne_of_adj hab1) (G.ne_of_adj hac1) (G.ne_of_adj hbc1) i12)
    (not_two_of_inter (G.ne_of_adj hab1) (G.ne_of_adj hac1) (G.ne_of_adj hbc1) i13)
    (not_two_of_inter (G.ne_of_adj hab2) (G.ne_of_adj hac2) (G.ne_of_adj hbc2) i23)

end bridge

end TuzaNu3

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ G hν
  exact TuzaNu3.exists_reducible G hν
