import OMAStatements.S_oeis_a144876

namespace OMA.S_oeis_a144876

def badShape (a : Shape) : Prop :=
  ∃ x y : Cell, x ≠ y ∧ x ∉ a ∧ y ∉ a ∧
    (∀ z, adjacent x z → z ∈ a) ∧ (∀ z, adjacent y z → z ∈ a)

private def moveCell (sw : Bool) (sx sy : ℤ) (off c : Cell) : Cell :=
  let d := if sw then (c.2,c.1) else c
  (off.1 + sx*d.1, off.2 + sy*d.2)

private def invX (sw : Bool) (sx sy : ℤ) := if sw then sy else sx
private def invY (sw : Bool) (sx sy : ℤ) := if sw then sx else sy
private def invOff (sw : Bool) (sx sy : ℤ) (off : Cell) : Cell :=
  if sw then (-(sy*off.2),-(sx*off.1)) else (-(sx*off.1),-(sy*off.2))

private theorem moveCell_leftInv (sw : Bool) {sx sy : ℤ}
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (off : Cell) :
    Function.LeftInverse
      (moveCell sw (invX sw sx sy) (invY sw sx sy) (invOff sw sx sy off))
      (moveCell sw sx sy off) := by
  rintro ⟨x,y⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases sw <;>
    simp [moveCell, invX, invY, invOff]

private theorem moveCell_rightInv (sw : Bool) {sx sy : ℤ}
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (off : Cell) :
    Function.RightInverse
      (moveCell sw (invX sw sx sy) (invY sw sx sy) (invOff sw sx sy off))
      (moveCell sw sx sy off) := by
  rintro ⟨x,y⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases sw <;>
    simp [moveCell, invX, invY, invOff]

private theorem moveCell_adj (sw : Bool) {sx sy : ℤ}
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (off p q : Cell) :
    adjacent (moveCell sw sx sy off p) (moveCell sw sx sy off q) ↔ adjacent p q := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> cases sw <;>
    simp only [adjacent, moveCell, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul] <;>
    omega

theorem congruent_card {a b : Shape} (h : congruent a b) : a.card = b.card := by
  obtain ⟨sw,sx,sy,off,hx,hy,rfl⟩ := h
  exact (Finset.card_image_of_injective _ (moveCell_leftInv sw hx hy off).injective).symm

theorem congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨sw,sx,sy,off,hx,hy,rfl⟩ := h
  refine ⟨sw, invX sw sx sy, invY sw sx sy, invOff sw sx sy off, ?_, ?_, ?_⟩
  · cases sw <;> simp [invX, hx, hy]
  · cases sw <;> simp [invY, hx, hy]
  · change a = (a.image (moveCell sw sx sy off)).image (moveCell sw (invX sw sx sy) (invY sw sx sy) (invOff sw sx sy off))
    rw [Finset.image_image]
    have he : (moveCell sw (invX sw sx sy) (invY sw sx sy) (invOff sw sx sy off)) ∘ (moveCell sw sx sy off) = id :=
      funext (moveCell_leftInv sw hx hy off)
    rw [he, Finset.image_id]

theorem badShape_of_congruent {a b : Shape} (h : congruent a b) : badShape a → badShape b := by
  obtain ⟨sw,sx,sy,off,hx,hy,rfl⟩ := h
  let f := moveCell sw sx sy off
  have hi : Function.Injective f := (moveCell_leftInv sw hx hy off).injective
  have hs : Function.Surjective f := (moveCell_rightInv sw hx hy off).surjective
  have covered (x : Cell) (hh : ∀ z, adjacent x z → z ∈ a) :
      ∀ z, adjacent (f x) z → z ∈ a.image f := by
    intro z hz
    obtain ⟨t,rfl⟩ := hs z
    exact Finset.mem_image_of_mem f (hh t ((moveCell_adj sw hx hy off _ _).mp hz))
  rintro ⟨x,y,hxy,hx0,hy0,hxx,hyy⟩
  refine ⟨f x, f y, fun h => hxy (hi h), ?_, ?_, covered x hxx, covered y hyy⟩
  · rintro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    exact hx0 (hi he ▸ hz)
  · rintro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    exact hy0 (hi he ▸ hz)

private def smallGraph (a : Shape) : SimpleGraph {v // v ∈ a} where
  Adj u v := adjacent u.1 v.1
  symm := ⟨by
    intro u v h
    unfold adjacent at *
    omega⟩
  loopless := ⟨by
    intro u h
    unfold adjacent at h
    omega⟩

private theorem smallWalkBounds {a : Shape} {u v : { x // x ∈ a }}
    (w : (smallGraph a).Walk u v) :
    -(w.length : ℤ) ≤ v.val.1 - u.val.1 ∧ v.val.1 - u.val.1 ≤ w.length ∧
    -(w.length : ℤ) ≤ v.val.2 - u.val.2 ∧ v.val.2 - u.val.2 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u z v h w ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : adjacent u.val z.val := h
    unfold adjacent at ha
    omega

private noncomputable def smallAnchor (a : Shape) : Cell :=
  if h : a.Nonempty then h.choose else (0, 0)

private theorem smallAnchor_mem {a : Shape} (ha : a.Nonempty) : smallAnchor a ∈ a := by
  simpa [smallAnchor, ha] using ha.choose_spec

private noncomputable def smallNormal (a : Shape) : Shape :=
  a.image (fun v => v - smallAnchor a)

private theorem smallNormal_injective {a b : Shape} (h : smallNormal a = smallNormal b) :
    congruent a b := by
  refine ⟨false, 1, 1, smallAnchor b - smallAnchor a, Or.inl rfl, Or.inl rfl, ?_⟩
  change b = a.image (fun v => ((smallAnchor b).1 - (smallAnchor a).1 + 1 * v.1,
    (smallAnchor b).2 - (smallAnchor a).2 + 1 * v.2))
  simp only [one_mul]
  ext v
  constructor
  · intro hv
    have hv' : v - smallAnchor b ∈ smallNormal b := Finset.mem_image_of_mem _ hv
    rw [← h] at hv'
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv'
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
    exact Finset.mem_image.mpr ⟨u, hu, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hu' : u - smallAnchor a ∈ smallNormal a := Finset.mem_image_of_mem _ hu
    rw [h] at hu'
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hu'
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
    have hve : v = ((smallAnchor b).1 - (smallAnchor a).1 + u.1,
        (smallAnchor b).2 - (smallAnchor a).2 + u.2) :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    exact hve ▸ hv

theorem small_bound (t : ℕ) : ∃ B : ℕ, ∀ pieces : Finset Shape,
    distinctPolyominoes pieces → (pieces.filter (fun a => a.card ≤ t)).card ≤ B := by
  classical
  let coords := Finset.Icc (-(t : ℤ)) (t : ℤ)
  let box := coords.product coords
  refine ⟨box.powerset.card, fun pieces hp => ?_⟩
  apply Finset.card_le_card_of_injOn smallNormal
  · intro a ha
    obtain ⟨ha, hat⟩ := Finset.mem_filter.mp ha
    have hpoly := hp.1 a ha
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    let u : {c // c ∈ a} := ⟨smallAnchor a, smallAnchor_mem hpoly.1⟩
    let z : {c // c ∈ a} := ⟨v, hv⟩
    have hr : (smallGraph a).Reachable u z :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hpoly.2 u z)
    apply hr.elim_path
    intro p
    have hl := p.property.length_lt
    rw [Fintype.card_coe] at hl
    have hw := smallWalkBounds p.val
    change -(p.val.length : ℤ) ≤ v.1 - (smallAnchor a).1 ∧
      v.1 - (smallAnchor a).1 ≤ p.val.length ∧
      -(p.val.length : ℤ) ≤ v.2 - (smallAnchor a).2 ∧
      v.2 - (smallAnchor a).2 ≤ p.val.length at hw
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by change -(t : ℤ) ≤ v.1 - (smallAnchor a).1; omega,
              by change v.1 - (smallAnchor a).1 ≤ t; omega⟩,
           Finset.mem_Icc.mpr ⟨by change -(t : ℤ) ≤ v.2 - (smallAnchor a).2; omega,
              by change v.2 - (smallAnchor a).2 ≤ t; omega⟩⟩
  · intro a ha b hb he
    exact hp.2 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (smallNormal_injective he)

private theorem cell_mem_square_iff {n : ℕ} {z : Cell} :
    z ∈ square n ↔ 0 ≤ z.1 ∧ z.1 < (n : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (n : ℤ) := by
  constructor
  · rintro hz
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    simp only [Finset.mem_range] at hi hj
    dsimp
    omega
  · rintro ⟨hx,hxn,hy,hyn⟩
    refine Finset.mem_image.mpr ⟨(z.1.toNat,z.2.toNat),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    · exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

private theorem surrounded_mem_square {n : ℕ} {a : Shape} {x : Cell}
    (ha : a ⊆ square n) (hx : ∀ z, adjacent x z → z ∈ a) : x ∈ square n := by
  have hv : (x.1,x.2+1) ∈ a := hx _ (Or.inl ⟨rfl,Or.inl rfl⟩)
  have hh : (x.1+1,x.2) ∈ a := hx _ (Or.inr ⟨rfl,Or.inl rfl⟩)
  have v := cell_mem_square_iff.mp (ha hv)
  have h := cell_mem_square_iff.mp (ha hh)
  exact cell_mem_square_iff.mpr ⟨v.1,v.2.1,h.2.2⟩

private theorem surrounded_singleton_tile {n : ℕ} {tiles : Finset Shape}
    (hd : distinctPolyominoes tiles) (ht : dissects n tiles) {a : Shape} (ha : a ∈ tiles)
    {x : Cell} (hout : x ∉ a) (hs : ∀ z, adjacent x z → z ∈ a) : ({x} : Shape) ∈ tiles := by
  have hsub : a ⊆ square n := by
    intro z hz
    rw [← ht.1]
    exact Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
  have hx := surrounded_mem_square hsub hs
  rw [← ht.1] at hx
  obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hx
  have hba : b ≠ a := by
    rintro rfl
    exact hout hxb
  have dis := Finset.disjoint_left.mp (ht.2 b hb a ha hba)
  have heq : b = {x} := by
    apply Finset.Subset.antisymm
    · intro z hz
      have path := (hd.1 b hb).2 ⟨x,hxb⟩ ⟨z,hz⟩
      rcases path.cases_head with h | ⟨u,step,_⟩
      · exact Finset.mem_singleton.mpr (congrArg Subtype.val h.symm)
      · exact (dis u.property (hs u.val step)).elim
    · exact Finset.singleton_subset_iff.mpr hxb
  rwa [← heq]

private theorem translate_singleton_congruent (x y : Cell) :
    congruent ({x} : Shape) {y} := by
  refine ⟨false,1,1,(y.1-x.1,y.2-x.2),Or.inl rfl,Or.inl rfl,?_⟩
  simp

theorem no_bad_tile (n : ℕ) (tiles : Finset Shape) (hd : distinctPolyominoes tiles)
    (ht : dissects n tiles) (a : Shape) (ha : a ∈ tiles) : ¬ badShape a := by
  rintro ⟨x,y,hxy,hx,hy,hsx,hsy⟩
  have tx := surrounded_singleton_tile hd ht ha hx hsx
  have ty := surrounded_singleton_tile hd ht ha hy hsy
  have heq := hd.2 _ tx _ ty (translate_singleton_congruent x y)
  exact hxy (Finset.singleton_inj.mp heq)

private theorem cageSymm {u v : Cell} (h : adjacent u v) : adjacent v u := by
  unfold adjacent at *
  tauto

private theorem cageReverse {s : Shape} {u v : {c // c ∈ s}}
    (h : Relation.ReflTransGen (fun a b : {c // c ∈ s} => adjacent a.val b.val) u v) :
    Relation.ReflTransGen (fun a b : {c // c ∈ s} => adjacent a.val b.val) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (r := fun a b : {c // c ∈ s} => adjacent a.val b.val) (cageSymm he)).trans ih

private theorem cageInsert {s : Shape} (hs : polyomino s) (x y : Cell) (hy : y ∈ s)
    (hxy : adjacent x y) : polyomino (insert x s) := by
  let incl (a : {c // c ∈ s}) : {c // c ∈ insert x s} := ⟨a, Finset.mem_insert_of_mem a.property⟩
  let r := incl ⟨y,hy⟩
  have reach (v : {c // c ∈ insert x s}) :
      Relation.ReflTransGen (fun a b : {c // c ∈ insert x s} => adjacent a.val b.val) r v := by
    rcases Finset.mem_insert.mp v.property with hx | hv
    · exact .single (by change adjacent y v.val; rw [hx]; exact cageSymm hxy)
    · exact Relation.ReflTransGen.lift (p := fun a b : {c // c ∈ insert x s} => adjacent a.val b.val) incl (fun _ _ hab => hab) _ _ (hs.2 ⟨y,hy⟩ ⟨v,hv⟩)
  exact ⟨⟨x,Finset.mem_insert_self _ _⟩, fun p q => (cageReverse (reach p)).trans (reach q)⟩

private def cageBase : Shape := {(0,0)}
private theorem cageBasePoly : polyomino cageBase := by
  refine ⟨⟨(0,0),by decide⟩, ?_⟩
  intro p q
  have hp : p.val = (0,0) := Finset.mem_singleton.mp p.property
  have hq : q.val = (0,0) := Finset.mem_singleton.mp q.property
  have e : p = q := Subtype.ext (hp.trans hq.symm)
  rw [e]

private def cage1 : Shape := insert (1, 0) cageBase
private theorem cage1Poly : polyomino cage1 :=
  cageInsert cageBasePoly (1, 0) (0, 0) (by decide) (by unfold adjacent; decide)

private def cage2 : Shape := insert (2, 0) cage1
private theorem cage2Poly : polyomino cage2 :=
  cageInsert cage1Poly (2, 0) (1, 0) (by decide) (by unfold adjacent; decide)

private def cage3 : Shape := insert (3, 0) cage2
private theorem cage3Poly : polyomino cage3 :=
  cageInsert cage2Poly (3, 0) (2, 0) (by decide) (by unfold adjacent; decide)

private def cage4 : Shape := insert (4, 0) cage3
private theorem cage4Poly : polyomino cage4 :=
  cageInsert cage3Poly (4, 0) (3, 0) (by decide) (by unfold adjacent; decide)

private def cage5 : Shape := insert (0, 1) cage4
private theorem cage5Poly : polyomino cage5 :=
  cageInsert cage4Poly (0, 1) (0, 0) (by decide) (by unfold adjacent; decide)

private def cage6 : Shape := insert (2, 1) cage5
private theorem cage6Poly : polyomino cage6 :=
  cageInsert cage5Poly (2, 1) (2, 0) (by decide) (by unfold adjacent; decide)

private def cage7 : Shape := insert (4, 1) cage6
private theorem cage7Poly : polyomino cage7 :=
  cageInsert cage6Poly (4, 1) (4, 0) (by decide) (by unfold adjacent; decide)

private def cage8 : Shape := insert (0, 2) cage7
private theorem cage8Poly : polyomino cage8 :=
  cageInsert cage7Poly (0, 2) (0, 1) (by decide) (by unfold adjacent; decide)

private def cage9 : Shape := insert (1, 2) cage8
private theorem cage9Poly : polyomino cage9 :=
  cageInsert cage8Poly (1, 2) (0, 2) (by decide) (by unfold adjacent; decide)

private def cage10 : Shape := insert (2, 2) cage9
private theorem cage10Poly : polyomino cage10 :=
  cageInsert cage9Poly (2, 2) (2, 1) (by decide) (by unfold adjacent; decide)

private def cage11 : Shape := insert (3, 2) cage10
private theorem cage11Poly : polyomino cage11 :=
  cageInsert cage10Poly (3, 2) (2, 2) (by decide) (by unfold adjacent; decide)

private def cage12 : Shape := insert (4, 2) cage11
private theorem cage12Poly : polyomino cage12 :=
  cageInsert cage11Poly (4, 2) (4, 1) (by decide) (by unfold adjacent; decide)

private def cage13 : Shape := insert (5, 0) cage12
private theorem cage13Poly : polyomino cage13 :=
  cageInsert cage12Poly (5, 0) (4, 0) (by decide) (by unfold adjacent; decide)

private theorem allFour (s : Shape) (a b : ℤ)
    (hl : (a-1,b) ∈ s) (hr : (a+1,b) ∈ s) (hd : (a,b-1) ∈ s) (hu : (a,b+1) ∈ s) :
    ∀ z, adjacent (a,b) z → z ∈ s := by
  rintro ⟨u,v⟩ h
  change (a=u ∧ (b+1=v ∨ v+1=b)) ∨ (b=v ∧ (a+1=u ∨ u+1=a)) at h
  rcases h with ⟨rfl,h|h⟩ | ⟨rfl,h|h⟩
  · simpa [← h] using hu
  · simpa [show v=b-1 by omega] using hd
  · simpa [← h] using hr
  · simpa [show u=a-1 by omega] using hl

private theorem cage12Bad : badShape cage12 := by
  refine ⟨(1,1),(3,1),by decide,by decide,by decide,?_,?_⟩
  · exact allFour _ 1 1 (by decide) (by decide) (by decide) (by decide)
  · exact allFour _ 3 1 (by decide) (by decide) (by decide) (by decide)

private theorem cage13Bad : badShape cage13 := by
  refine ⟨(1,1),(3,1),by decide,by decide,by decide,?_,?_⟩
  · exact allFour _ 1 1 (by decide) (by decide) (by decide) (by decide)
  · exact allFour _ 3 1 (by decide) (by decide) (by decide) (by decide)

theorem two_bad_shapes : ∃ A B : Shape, polyomino A ∧ polyomino B ∧ badShape A ∧
    badShape B ∧ A.card ≠ B.card :=
  ⟨cage12,cage13,cage12Poly,cage13Poly,cage12Bad,cage13Bad,by decide⟩

def stick (n : ℕ) : Shape :=
  (Finset.range n).image fun i : ℕ => ((i : ℤ), (0 : ℤ))

theorem stick_card (n : ℕ) : (stick n).card = n := by
  rw [stick, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have he : (i : ℤ) = (j : ℤ) := congrArg Prod.fst h
  exact_mod_cast he

theorem stick_poly {n : ℕ} (hn : 0 < n) : polyomino (stick n) := by
  let cell (i : ℕ) (hi : i < n) : {p // p ∈ stick n} :=
    ⟨((i : ℤ),0), Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩
  let path (p q : {p // p ∈ stick n}) :=
    Relation.ReflTransGen (fun a b : {p // p ∈ stick n} => adjacent a.val b.val) p q
  have reach (i : ℕ) (hi : i < n) :
      path (cell 0 hn) (cell i hi) ∧ path (cell i hi) (cell 0 hn) := by
    induction i with
    | zero => exact ⟨.refl,.refl⟩
    | succ i ih =>
      have hi' : i < n := by omega
      obtain ⟨there,back⟩ := ih hi'
      have f : adjacent (cell i hi').val (cell (i+1) hi).val :=
        Or.inr ⟨rfl,Or.inl (by simp [cell])⟩
      have r : adjacent (cell (i+1) hi).val (cell i hi').val :=
        Or.inr ⟨rfl,Or.inr (by simp [cell])⟩
      exact ⟨there.tail f,back.head r⟩
  refine ⟨⟨_,(cell 0 hn).property⟩,?_⟩
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  exact (reach i (Finset.mem_range.mp hi)).2.trans (reach j (Finset.mem_range.mp hj)).1

theorem many_sticks (B : ℕ) : ∃ n : ℕ, 0 < n ∧ ∃ pieces : Finset Shape,
    distinctPolyominoes pieces ∧ (∑ a ∈ pieces, a.card) = n^2 ∧ B+2 ≤ pieces.card := by
  let s := fun i : ℕ => stick (2*i+1)
  have hinj : Function.Injective s := by
    intro i j h
    have he := congrArg Finset.card h
    simp only [s,stick_card] at he
    omega
  let n := B+2
  refine ⟨n,by dsimp [n]; omega,(Finset.range n).image s,⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact stick_poly (by omega)
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have he := congruent_card hab
    simp only [s,stick_card] at he
    exact congrArg s (by omega)
  · rw [Finset.sum_image hinj.injOn]
    simp only [s,stick_card]
    suffices ∀ k : ℕ, (∑ i ∈ Finset.range k, (2*i+1)) = k^2 from this n
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_range]

private theorem exchange_refl (a : Shape) : congruent a a := by
  refine ⟨false,1,1,(0,0),Or.inl rfl,Or.inl rfl,?_⟩
  simp

private theorem exchange_insert (csymm : ∀ {a b : Shape}, congruent a b → congruent b a)
    {s : Finset Shape} {p : Shape} (hs : distinctPolyominoes s) (hp : polyomino p)
    (hnew : ∀ t ∈ s, ¬congruent p t) : distinctPolyominoes (insert p s) := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hp
    · exact hs.1 a ha
  · intro a ha b hb hc
    rcases Finset.mem_insert.mp ha with e | har
    · subst a
      rcases Finset.mem_insert.mp hb with e | hbr
      · exact e.symm
      · exact False.elim (hnew b hbr hc)
    · rcases Finset.mem_insert.mp hb with e | hbr
      · subst b
        exact False.elim (hnew a har (csymm hc))
      · exact hs.2 a har b hbr hc

theorem exchange_competitor
    (ccard : ∀ {a b : Shape}, congruent a b → a.card=b.card)
    (csymm : ∀ {a b : Shape}, congruent a b → congruent b a)
    (exact_size : ∀ m : ℕ, 0 < m → ∃ C : Shape, polyomino C ∧ C.card=m)
    {tiles : Finset Shape} {A B x y : Shape}
    (htiles : distinctPolyominoes tiles) (hA : polyomino A) (hB : polyomino B)
    (hab : A.card ≠ B.card) (hAmiss : ∀ t ∈ tiles, ¬congruent A t)
    (hBmiss : ∀ t ∈ tiles, ¬congruent B t)
    (hx : x ∈ tiles) (hy : y ∈ tiles) (hxy : x≠y)
    (hmax : ∀ t ∈ tiles, t.card ≤ x.card) (hylarge : A.card+B.card < y.card) :
    ∃ new : Finset Shape, distinctPolyominoes new ∧
      (∑ a ∈ new, a.card)=(∑ a ∈ tiles, a.card) ∧ tiles.card < new.card := by
  let R := (tiles.erase x).erase y
  have hy' : y ∈ tiles.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hr {t : Shape} (ht : t ∈ R) : t ∈ tiles :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
  have hrp : distinctPolyominoes R :=
    ⟨fun t ht => htiles.1 t (hr ht),fun t ht u hu => htiles.2 t (hr ht) u (hr hu)⟩
  have hm := hmax y hy
  obtain ⟨C,hC,hsize⟩ := exact_size (x.card+y.card-A.card-B.card) (by omega)
  have hbig : x.card<C.card := by omega
  have aR : ∀ t ∈ R, ¬congruent A t := fun t ht => hAmiss t (hr ht)
  have a0 : A ∉ R := fun ht => aR A ht (exchange_refl A)
  have bs : ∀ t ∈ insert A R, ¬congruent B t := by
    intro t ht hc
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hab (ccard hc).symm
    · exact hBmiss t (hr ht) hc
  have b0 : B ∉ insert A R := fun ht => bs B ht (exchange_refl B)
  have cs : ∀ t ∈ insert B (insert A R), ¬congruent C t := by
    intro t ht hc
    have ce := ccard hc
    rcases Finset.mem_insert.mp ht with rfl|ht
    · omega
    rcases Finset.mem_insert.mp ht with rfl|ht
    · omega
    · have := hmax t (hr ht)
      omega
  have c0 : C ∉ insert B (insert A R) := fun ht => cs C ht (exchange_refl C)
  refine ⟨insert C (insert B (insert A R)),exchange_insert csymm
    (exchange_insert csymm (exchange_insert csymm hrp hA aR) hB bs) hC cs,?_,?_⟩
  · rw [Finset.sum_insert c0,Finset.sum_insert b0,Finset.sum_insert a0]
    have h1 := tiles.sum_erase_add (fun a : Shape => a.card) hx
    have h2 := (tiles.erase x).sum_erase_add (fun a : Shape => a.card) hy'
    change (∑ a ∈ R, a.card) + y.card = _ at h2
    omega
  · rw [Finset.card_insert_of_notMem c0,Finset.card_insert_of_notMem b0,Finset.card_insert_of_notMem a0]
    have h1 := Finset.card_erase_add_one hx
    have h2 := Finset.card_erase_add_one hy'
    change R.card+1=_ at h2
    omega

private theorem area_of_dissection {n : ℕ} {tiles : Finset Shape} (h : dissects n tiles) :
    (∑ a ∈ tiles, a.card) = n^2 := by
  classical
  have hj : Function.Injective (fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ))) := by
    intro a b h
    have hf : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.fst h
    have hs : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast hf) (by exact_mod_cast hs)
  calc
    _ = (tiles.biUnion id).card := (Finset.card_biUnion h.2).symm
    _ = (square n).card := congrArg Finset.card h.1
    _ = _ := by rw [square,Finset.card_image_of_injective _ hj]; simp [pow_two]

private theorem two_large {tiles : Finset Shape} {B t : ℕ} (hsize : B+2 ≤ tiles.card)
    (hsmall : (tiles.filter (fun a => a.card ≤ t)).card ≤ B) :
    ∃ x ∈ tiles, ∃ y ∈ tiles, x ≠ y ∧ (∀ a ∈ tiles, a.card ≤ x.card) ∧ t < y.card := by
  classical
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image tiles Finset.card
    (Finset.card_pos.mp (by omega))
  have hm : ¬ tiles.erase x ⊆ tiles.filter (fun a => a.card ≤ t) := by
    intro h
    have h1 := (Finset.card_le_card h).trans hsmall
    rw [Finset.card_erase_of_mem hx] at h1
    omega
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hm
  obtain ⟨hne,hyt⟩ := Finset.mem_erase.mp hy
  refine ⟨x,hx,y,hyt,hne.symm,hmax,?_⟩
  exact lt_of_not_ge (fun he => hy' (Finset.mem_filter.mpr ⟨hyt,he⟩))

private theorem refute_areas : ¬ (∀ n : ℕ, 0 < n → ∃ tiles : Finset Shape,
    distinctPolyominoes tiles ∧ dissects n tiles ∧
      ∀ candidates : Finset Shape, distinctPolyominoes candidates →
        (∑ a ∈ candidates, a.card) = n^2 → candidates.card ≤ tiles.card) := by
  classical
  intro claim
  obtain ⟨a,b,ha,hb,hba,hbb,hab⟩ := two_bad_shapes
  obtain ⟨B,hB⟩ := small_bound (a.card + b.card)
  obtain ⟨n,hn,sticks,hst,hsarea,hsl⟩ := many_sticks B
  obtain ⟨tiles,hp,ht,opt⟩ := claim n hn
  have hsize := hsl.trans (opt sticks hst hsarea)
  obtain ⟨x,hx,y,hy,hxy,hmax,hyl⟩ := two_large hsize (hB tiles hp)
  have amiss : ∀ s ∈ tiles, ¬ congruent a s := by
    intro s hs h
    exact no_bad_tile n tiles hp ht s hs (badShape_of_congruent h hba)
  have bmiss : ∀ s ∈ tiles, ¬ congruent b s := by
    intro s hs h
    exact no_bad_tile n tiles hp ht s hs (badShape_of_congruent h hbb)
  have hstick : ∀ m : ℕ, 0 < m → ∃ s : Shape, polyomino s ∧ s.card = m := by
    exact fun m hm => ⟨stick m,stick_poly hm,stick_card m⟩
  obtain ⟨new,hnew,harea,hgt⟩ := exchange_competitor
    congruent_card congruent_symm hstick hp ha hb hab amiss bmiss hx hy hxy hmax hyl
  exact (not_le_of_gt hgt) (opt new hnew (harea.trans (area_of_dissection ht)))

end OMA.S_oeis_a144876

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144876.main) := by
  exact OMA.S_oeis_a144876.refute_areas
