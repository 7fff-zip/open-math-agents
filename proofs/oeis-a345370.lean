import OMAStatements.S_oeis_a345370

namespace Proof_S_oeis_a345370

open OMA.S_oeis_a345370
open scoped BigOperators

private lemma bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h | h
  · left
    rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one]

private lemma bit_add_self (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = -x + x := congrArg (· + x) (ZMod.neg_eq_self_mod_two x).symm
    _ = 0 := neg_add_cancel x

private def indicator (b : Bool) : ZMod 2 := if b then 1 else 0

private def selection (f : Fin 12 → Fin 12 → Fin 12) (b : Fin 12 → Bool) :
    Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j => indicator (b (f i j))

private def ones : Matrix (Fin 12) (Fin 12) (ZMod 2) := Matrix.of fun _ _ => 1

private lemma det_zero_of_row_sum (A : Matrix (Fin 12) (Fin 12) (ZMod 2))
    (h : ∀ i, ∑ j, A i j = 0) : A.det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro he
    have hh := congrFun he (0 : Fin 12)
    exact one_ne_zero hh
  · ext i
    simpa [Matrix.mulVec, dotProduct] using h i

-- Complementary symbol selections have equal determinants in characteristic two.
private lemma det_complement (f : Fin 12 → Fin 12 → Fin 12)
    (hf : ∀ i, Function.Injective (f i)) (b : Fin 12 → Bool) :
    (selection f (fun k => !b k)).det = (selection f b).det := by
  let A := selection f b
  let B := selection f (fun k => !b k)
  let t : ZMod 2 := ∑ k, indicator (b k)
  have rows (i : Fin 12) : ∑ j, A i j = t := by
    let e := Equiv.ofBijective (f i) ⟨hf i, Finite.surjective_of_injective (hf i)⟩
    exact Equiv.sum_comp e (fun k => indicator (b k))
  have sixPairs : (∑ _ : Fin 12, (1 : ZMod 2)) = 0 := by
    simp
    decide
  have complement : B = A + ones := by
    ext i j
    change indicator (!b (f i j)) = indicator (b (f i j)) + 1
    cases b (f i j) <;> decide
  rcases bit_cases t with ht | ht
  · change B.det = A.det
    rw [det_zero_of_row_sum A (fun i => (rows i).trans ht)]
    apply det_zero_of_row_sum
    intro i
    rw [complement]
    change ∑ j, (A i j + 1) = 0
    rw [Finset.sum_add_distrib, rows, ht, sixPairs, add_zero]
  · have mul_ones : A * ones = ones := by
      ext i j
      simpa [Matrix.mul_apply, ones] using (rows i).trans ht
    have ones_sq : ones * ones = 0 := by
      ext i j
      simpa [Matrix.mul_apply, ones] using sixPairs
    have sq : (1 + ones) * (1 + ones) = 1 := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, one_mul, ones_sq, add_zero, add_assoc]
      have hh : ones + ones = 0 := by
        ext i j
        exact bit_add_self _
      rw [hh, add_zero]
    have unit_det : (1 + ones).det = 1 := by
      have hh := congrArg Matrix.det sq
      rw [Matrix.det_mul, Matrix.det_one] at hh
      rcases bit_cases (1 + ones).det with hz | ho
      · rw [hz, zero_mul] at hh
        exact (zero_ne_one hh).elim
      · exact ho
    change B.det = A.det
    have factor : B = A * (1 + ones) := by
      rw [complement, mul_add, mul_one, mul_ones]
    rw [factor, Matrix.det_mul, unit_det, mul_one]

private lemma total_det_zero (f : Fin 12 → Fin 12 → Fin 12)
    (hf : ∀ i, Function.Injective (f i)) :
    (∑ b : Fin 12 → Bool, (selection f b).det) = 0 := by
  refine Finset.sum_involution (fun b _ k => !b k) ?_ ?_ (by simp) ?_
  · intro b _
    rw [det_complement f hf b]
    exact bit_add_self _
  · intro b _ _ h
    have hh := congrFun h (0 : Fin 12)
    cases b (0 : Fin 12) <;> simp_all
  · intro b _
    funext k
    simp

-- Toggling an unused symbol pairs every term for a nonsurjective symbol map.
private lemma sum_indicators (g : Fin 12 → Fin 12) :
    (∑ b : Fin 12 → Bool, ∏ i, indicator (b (g i))) =
      if Function.Injective g then (1 : ZMod 2) else 0 := by
  classical
  by_cases hg : Function.Injective g
  · rw [if_pos hg, Finset.sum_eq_single (fun _ => true)]
    · simp [indicator]
    · intro b _ hb
      have hh : ∃ k, b k = false := by
        by_contra! hc
        exact hb (funext fun k => by cases h : b k <;> simp_all)
      obtain ⟨k, hk⟩ := hh
      obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hg k
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator, hk])
    · simp
  · rw [if_neg hg]
    have hsurj : ¬Function.Surjective g := fun hs =>
      hg (Finite.injective_iff_surjective.mpr hs)
    unfold Function.Surjective at hsurj
    push Not at hsurj
    obtain ⟨k, hk⟩ := hsurj
    let flip (b : Fin 12 → Bool) (j : Fin 12) : Bool :=
      if j = k then !b j else b j
    refine Finset.sum_involution (fun b _ => flip b) ?_ ?_ (by simp) ?_
    · intro b _
      have he : (∏ i, indicator (flip b (g i))) = ∏ i, indicator (b (g i)) :=
        Finset.prod_congr rfl (fun i _ => by simp [flip, hk i])
      rw [he]
      exact bit_add_self _
    · intro b _ _ h
      have hh := congrFun h k
      simp only [flip, if_pos rfl] at hh
      cases b k <;> simp_all
    · intro b _
      funext j
      by_cases hj : j = k <;> simp [flip, hj]

private lemma det_selection (f : Fin 12 → Fin 12 → Fin 12) (b : Fin 12 → Bool) :
    (selection f b).det = ∑ σ : Equiv.Perm (Fin 12), ∏ i, indicator (b (f i (σ i))) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  change Equiv.Perm.sign σ • (∏ i, indicator (b (f i (σ i)))) = _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, ZMod.neg_eq_self_mod_two]

private lemma even_transCount (f : Fin 12 → Fin 12 → Fin 12)
    (hf : IsDLS 12 f) : 2 ∣ transCount 12 f := by
  classical
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := total_det_zero f hf.1
  simp only [det_selection] at h
  rw [Finset.sum_comm] at h
  simp_rw [sum_indicators, Finset.sum_boole] at h
  rw [transCount, Set.ncard_eq_toFinset_card]
  have hset :
      ({σ : Equiv.Perm (Fin 12) | Function.Injective (fun i => f i (σ i))} : Set _).toFinset =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 12) =>
          Function.Injective (fun i => f i (σ i))) := by
    ext σ
    simp
  simpa [hset] using h

private abbrev Coord := ZMod 3 × Fin 4
private abbrev Block := ZMod 3 → Fin 4 → Fin 4 → Fin 4

private def coords : Fin 12 ≃ Coord where
  toFun := ![(0,0), (1,0), (2,0), (0,1), (1,1), (2,1),
             (2,2), (1,2), (0,2), (2,3), (1,3), (0,3)]
  invFun p := (![![0,1,2], ![3,4,5], ![8,7,6], ![11,10,9]] :
    Fin 4 → Fin 3 → Fin 12) p.2 ⟨p.1.val, ZMod.val_lt _⟩
  left_inv := by decide
  right_inv := by decide

-- The same shift on rows and columns acts on the symbols by twice that shift.
private def blockSquare (l : Block) (r c : Coord) : Coord :=
  (r.1 + c.1, l (c.1 - r.1) r.2 c.2)

private def square (l : Block) (i j : Fin 12) : Fin 12 :=
  coords.symm (blockSquare l (coords i) (coords j))

private abbrev Transversal (l : Block) :=
  {t : Coord → Coord // Function.Injective t ∧
    Function.Injective (fun r => blockSquare l r (t r))}

private lemma card_transversal (l : Block) [Fintype (Transversal l)] :
    transCount 12 (square l) = Fintype.card (Transversal l) := by
  classical
  let e : {σ : Equiv.Perm (Fin 12) // Function.Injective (fun i => square l i (σ i))} ≃
      Transversal l := {
    toFun := fun σ => ⟨fun r => coords (σ.val (coords.symm r)), by
      refine ⟨coords.injective.comp (σ.val.injective.comp coords.symm.injective), ?_⟩
      have hp := coords.injective.comp (σ.property.comp coords.symm.injective)
      simpa [Function.comp_def, square] using hp⟩
    invFun := fun t => by
      let g : Fin 12 → Fin 12 := fun i => coords.symm (t.val (coords i))
      have hg : Function.Injective g :=
        coords.symm.injective.comp (t.property.1.comp coords.injective)
      refine ⟨Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩, ?_⟩
      change Function.Injective (fun i => square l i (g i))
      simpa [square, g, Function.comp_def] using
        coords.symm.injective.comp (t.property.2.comp coords.injective)
    left_inv := fun σ => Subtype.ext (Equiv.ext fun i => by
      change coords.symm (coords (σ.val (coords.symm (coords i)))) = σ.val i
      simp)
    right_inv := fun t => Subtype.ext (funext fun r => by
      change coords (coords.symm (t.val (coords (coords.symm r)))) = t.val r
      simp) }
  rw [transCount, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card)

private def shift (a : ZMod 3) (p : Coord) : Coord := (p.1 + a, p.2)

private lemma shift_injective (a : ZMod 3) : Function.Injective (shift a) := by
  intro r s h
  have h₁ : r.1 + a = s.1 + a := congrArg Prod.fst h
  have h₂ : (shift a r).2 = (shift a s).2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h₁) h₂

private lemma shift_square (l : Block) (a : ZMod 3) (r c : Coord) :
    blockSquare l (shift a r) (shift a c) = shift (a + a) (blockSquare l r c) := by
  simp [blockSquare, shift, add_add_add_comm, add_sub_add_right_eq_sub]

private lemma shift_cancel (p : Coord) : shift (-1) (shift 1 p) = p := by
  simp [shift]

private lemma shift_uncancel (p : Coord) : shift 1 (shift (-1) p) = p := by
  simp [shift]

private lemma shift_three_pos : ∀ p : Coord, shift 1 (shift 1 (shift 1 p)) = p := by decide
private lemma shift_three_neg : ∀ p : Coord, shift (-1) (shift (-1) (shift (-1) p)) = p := by decide

private def rotate (l : Block) : Function.End (Transversal l) := fun t =>
  ⟨fun r => shift 1 (t.val (shift (-1) r)), by
    refine ⟨(shift_injective 1).comp (t.property.1.comp (shift_injective (-1))), ?_⟩
    have h (r : Coord) :
        blockSquare l r (shift 1 (t.val (shift (-1) r))) =
          shift (1 + 1) (blockSquare l (shift (-1) r) (t.val (shift (-1) r))) := by
      rw [← shift_square, shift_uncancel]
    simp only [h]
    exact (shift_injective (1 + 1)).comp (t.property.2.comp (shift_injective (-1)))⟩

private lemma rotate_cube (l : Block) : rotate l ^ 3 = 1 := by
  funext t
  apply Subtype.ext
  funext r
  change shift 1 (shift 1 (shift 1 (t.val (shift (-1) (shift (-1) (shift (-1) r)))))) = t.val r
  rw [shift_three_neg, shift_three_pos]

private def extend (e : Equiv.Perm (ZMod 3)) (c : Fin 4 → Coord) (p : Coord) : Coord :=
  (e p.1 + (c p.2).1, (c p.2).2)

private lemma injective_extend (e : Equiv.Perm (ZMod 3)) (c : Fin 4 → Coord) :
    Function.Injective (extend e c) ↔ Function.Injective (fun x => (c x).2) := by
  constructor
  · intro h a b he
    have hp : extend e c (e.symm (-(c a).1), a) = extend e c (e.symm (-(c b).1), b) := by
      simp [extend, he]
    exact congrArg Prod.snd (h hp)
  · intro h a b he
    have hsnd : (extend e c a).2 = (extend e c b).2 := congrArg Prod.snd he
    have hb : a.2 = b.2 := h hsnd
    apply Prod.ext _ hb
    apply e.injective
    apply add_right_cancel (b := (c a.2).1)
    have hs : e a.1 + (c a.2).1 = e b.1 + (c b.2).1 := congrArg Prod.fst he
    simpa [hb] using hs

private lemma extend_symbols (l : Block) (c : Fin 4 → Coord) (p : Coord) :
    blockSquare l p (extend (Equiv.refl _) c p) =
      extend (Equiv.neg _) (fun x => ((c x).1, l (c x).1 x (c x).2)) p := by
  have hz : p.1 + p.1 = -p.1 := by
    have h : ∀ z : ZMod 3, z + z = -z := by decide
    exact h p.1
  simp [blockSquare, extend, ← add_assoc, hz]

private def choiceOK (l : Block) (c : Fin 4 → Coord) : Prop :=
  Function.Injective (fun x => (c x).2) ∧
  Function.Injective (fun x => l (c x).1 x (c x).2)

private lemma extend_fixed (c : Fin 4 → Coord) (p : Coord) :
    shift 1 (extend (Equiv.refl _) c (shift (-1) p)) =
      extend (Equiv.refl _) c p := by
  simp [shift, extend]
  abel

private lemma fixed_extend (l : Block) (t : (rotate l).fixedPoints) :
    t.val.val = extend (Equiv.refl _) (fun x => t.val.val (0, x)) := by
  have he : rotate l t.val = t.val := t.property
  have step (p : Coord) : shift 1 (t.val.val p) = t.val.val (shift 1 p) := by
    have h := congrArg (fun u : Transversal l => u.val (shift 1 p)) he
    simpa [rotate, shift_cancel] using h
  funext p
  rcases p with ⟨z, x⟩
  have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hcases z with rfl | rfl | rfl
  · simp [extend]
  · have h : shift 1 (0, x) = (1, x) := by simp [shift]
    rw [← h, ← step]
    simp [shift, extend, add_comm]
  · have h1 : shift 1 (0, x) = (1, x) := by simp [shift]
    have h2 : shift 1 (1, x) = (2, x) := by rfl
    rw [← h2, ← step, ← h1, ← step]
    simp [shift, extend]
    abel

-- A fixed transversal is determined by its choices on the four rows (0, x).
private noncomputable def fixed_choices (l : Block) :
    (rotate l).fixedPoints ≃ {c : Fin 4 → Coord // choiceOK l c} where
  toFun t := by
    let c : Fin 4 → Coord := fun x => t.val.val (0, x)
    have he : t.val.val = extend (Equiv.refl _) c := fixed_extend l t
    refine ⟨c, (injective_extend _ _).mp (he ▸ t.val.property.1), ?_⟩
    apply (injective_extend (Equiv.neg _)
      (fun x => ((c x).1, l (c x).1 x (c x).2))).mp
    have h := t.val.property.2
    simp only [he, extend_symbols] at h
    exact h
  invFun c := by
    let t : Transversal l := ⟨extend (Equiv.refl _) c.val, by
      refine ⟨(injective_extend _ _).mpr c.property.1, ?_⟩
      simp only [extend_symbols]
      exact (injective_extend (Equiv.neg _)
        (fun x => ((c.val x).1, l (c.val x).1 x (c.val x).2))).mpr c.property.2⟩
    exact ⟨t, Subtype.ext (funext (extend_fixed c.val))⟩
  left_inv t := Subtype.ext (Subtype.ext (fixed_extend l t).symm)
  right_inv c := Subtype.ext (funext fun x => by simp [extend])

private lemma transCount_modEq_choices (l : Block) [Fintype {c : Fin 4 → Coord // choiceOK l c}] :
    transCount 12 (square l) ≡ Fintype.card {c : Fin 4 → Coord // choiceOK l c} [MOD 3] := by
  classical
  let transFintype : Fintype (Transversal l) := Fintype.ofFinite _
  let transDecidableEq : DecidableEq (Transversal l) := Classical.decEq _
  have primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpow : rotate l ^ (3 ^ 1) = 1 := by rw [pow_one, rotate_cube]
  have h := Equiv.Perm.card_fixedPoints_modEq (f := rotate l) (p := 3) (n := 1) hpow
  simp only [← Nat.card_eq_fintype_card] at h
  calc
    transCount 12 (square l) = Nat.card (Transversal l) :=
      (card_transversal l).trans (Nat.card_eq_fintype_card).symm
    _ ≡ Nat.card ((rotate l).fixedPoints) [MOD 3] := h
    _ = Nat.card {c : Fin 4 → Coord // choiceOK l c} := Nat.card_congr (fixed_choices l)
    _ = _ := Nat.card_eq_fintype_card

private def blockFour : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![3,2,1,0], ![1,0,3,2], ![2,3,0,1]]

private def active (z : ZMod 3) : Bool := decide (z ≠ 0)

private def blockChoice (p : Fin 4 → Fin 4) (b : Bool) (x y : Fin 4) : Fin 4 :=
  if b then p (blockFour x y) else blockFour x y

private def twist (p : Fin 4 → Fin 4) : Block :=
  fun z => blockChoice p (active z)

private lemma coords_rev (i : Fin 12) :
    coords (Fin.rev i) = ((coords i).1, Fin.rev (coords i).2) := by
  have h : ∀ j : Fin 12, coords (Fin.rev j) = ((coords j).1, Fin.rev (coords j).2) := by
    decide
  exact h i

private lemma twist_dls (p : Fin 4 → Fin 4) (hp : Function.Injective p) :
    IsDLS 12 (square (twist p)) := by
  have rowFour : ∀ x, Function.Injective (blockFour x) := by decide
  have colFour : ∀ y, Function.Injective (fun x => blockFour x y) := by decide
  have rowBlock (b : ZMod 3) (x : Fin 4) : Function.Injective (twist p b x) := by
    change Function.Injective (fun y => twist p b x y)
    cases h : active b
    · simpa [twist, blockChoice, h] using rowFour x
    · simpa [twist, blockChoice, h, Function.comp_def] using hp.comp (rowFour x)
  have colBlock (b : ZMod 3) (y : Fin 4) :
      Function.Injective (fun x => twist p b x y) := by
    cases h : active b
    · simpa [twist, blockChoice, h] using colFour y
    · simpa [twist, blockChoice, h, Function.comp_def] using hp.comp (colFour y)
  have row (r : Coord) : Function.Injective (blockSquare (twist p) r) := by
    intro a b h
    have h₁ : r.1 + a.1 = r.1 + b.1 := congrArg Prod.fst h
    have he := add_left_cancel h₁
    have h₂ : twist p (a.1 - r.1) r.2 a.2 = twist p (b.1 - r.1) r.2 b.2 :=
      congrArg Prod.snd h
    rw [← he] at h₂
    exact Prod.ext he (rowBlock _ _ h₂)
  have col (c : Coord) : Function.Injective (fun r => blockSquare (twist p) r c) := by
    intro a b h
    have h₁ : a.1 + c.1 = b.1 + c.1 := congrArg Prod.fst h
    have he := add_right_cancel h₁
    have h₂ : twist p (c.1 - a.1) a.2 c.2 = twist p (c.1 - b.1) b.2 c.2 :=
      congrArg Prod.snd h
    rw [← he] at h₂
    exact Prod.ext he (colBlock _ _ h₂)
  have dbl : Function.Injective (fun z : ZMod 3 => z + z) := by decide
  have diag (d : Fin 4 → Fin 4) (hd : Function.Injective (fun x => blockFour x (d x))) :
      Function.Injective (fun r : Coord => blockSquare (twist p) r (r.1, d r.2)) := by
    intro a b h
    have h₁ : a.1 + a.1 = b.1 + b.1 := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have h₃ : blockFour a.2 (d a.2) = blockFour b.2 (d b.2) := by
      simpa [blockSquare, twist, blockChoice, active] using h₂
    exact Prod.ext (dbl h₁) (hd h₃)
  have mainFour : Function.Injective (fun x => blockFour x x) := by decide
  have antiFour : Function.Injective (fun x => blockFour x (Fin.rev x)) := by decide
  refine ⟨fun i => coords.symm.injective.comp ((row (coords i)).comp coords.injective),
    fun j => coords.symm.injective.comp ((col (coords j)).comp coords.injective), ?_, ?_⟩
  · exact coords.symm.injective.comp ((diag id mainFour).comp coords.injective)
  · simpa [Function.comp_def, square, coords_rev] using
      coords.symm.injective.comp ((diag Fin.rev antiFour).comp coords.injective)

private lemma identity_square : IsDLS 12 (square (twist id)) :=
  twist_dls id Function.injective_id

private lemma reverse_square : IsDLS 12 (square (twist Fin.rev)) :=
  twist_dls Fin.rev (by decide)

private abbrev Offset (b : Bool) := {z : ZMod 3 // active z = b}
private abbrev ValidBits (p : Fin 4 → Fin 4) (q : Equiv.Perm (Fin 4)) :=
  {b : Fin 4 → Bool // Function.Injective (fun x => blockChoice p (b x) x (q x))}

private noncomputable def choices_by_columns (p : Fin 4 → Fin 4) :
    {c : Fin 4 → Coord // choiceOK (twist p) c} ≃
      Σ (q : Equiv.Perm (Fin 4)) (b : ValidBits p q), ∀ x, Offset (b.val x) where
  toFun c :=
    let q := Equiv.ofBijective (fun x => (c.val x).2)
      ⟨c.property.1, Finite.surjective_of_injective c.property.1⟩
    ⟨q, ⟨(fun x => active (c.val x).1), c.property.2⟩, fun x => ⟨(c.val x).1, rfl⟩⟩
  invFun t := ⟨fun x => ((t.2.2 x).val, t.1 x), t.1.injective, by
    change Function.Injective (fun x => blockChoice p (active (t.2.2 x).val) x (t.1 x))
    have hz (x : Fin 4) : active (t.2.2 x).val = t.2.1.val x := (t.2.2 x).property
    simpa only [hz] using t.2.1.property⟩
  left_inv c := Subtype.ext (funext fun x => Prod.ext rfl rfl)
  right_inv := by
    rintro ⟨q, ⟨b, hb⟩, z⟩
    have hz (x : Fin 4) : active (z x).val = b x := (z x).property
    apply Sigma.ext
    · exact Equiv.ext fun _ => rfl
    · apply heq_of_eq
      apply Sigma.ext
      · exact Subtype.ext (funext hz)
      · apply Function.hfunext rfl
        intro x y hxy
        obtain rfl : x = y := eq_of_heq hxy
        exact (Subtype.heq_iff_coe_eq (fun u => by
          change (active u = active (z x).val) ↔ (active u = b x)
          rw [hz x])).mpr rfl

-- A nonzero shift offers two choices of offset, both with the same block value.
private def score (p : Fin 4 → Fin 4) : ℕ :=
  ∑ q : Equiv.Perm (Fin 4), ∑ b : Fin 4 → Bool,
    if Function.Injective (fun x => blockChoice p (b x) x (q x)) then
      ∏ x : Fin 4, if b x then 2 else 1
    else 0

private lemma offset_card (b : Bool) : Fintype.card (Offset b) = if b then 2 else 1 := by
  cases b <;> decide

private lemma card_choices (p : Fin 4 → Fin 4) [Fintype {c : Fin 4 → Coord // choiceOK (twist p) c}] :
    Fintype.card {c : Fin 4 → Coord // choiceOK (twist p) c} = score p := by
  classical
  rw [Fintype.card_congr (choices_by_columns p), Fintype.card_sigma, score]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_pi, offset_card]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subtype
    (p := fun b : Fin 4 → Bool => Function.Injective (fun x => blockChoice p (b x) x (q x)))
    _ ?_ (fun b => ∏ x : Fin 4, if b x then 2 else 1)
  intro b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private lemma score_id : score id = 648 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private lemma score_rev : score Fin.rev = 328 := by decide +kernel

private lemma distinct_counts : transCount 12 (square (twist id)) ≠ transCount 12 (square (twist Fin.rev)) := by
  classical
  have h1 := transCount_modEq_choices (twist id)
  have h2 := transCount_modEq_choices (twist Fin.rev)
  rw [card_choices, score_id] at h1
  rw [card_choices, score_rev] at h2
  intro h
  exact (by decide : ¬ (648 ≡ 328 [MOD 3])) (h1.symm.trans (h ▸ h2))

private lemma counts_finite : (counts 12).Finite := by
  refine (Set.finite_Iic (Nat.card (Equiv.Perm (Fin 12)))).subset ?_
  rintro k ⟨f, _, rfl⟩
  exact Set.ncard_le_card _

private lemma counts_even {k : ℕ} (hk : k ∈ counts 12) : 2 ∣ k := by
  obtain ⟨f, hf, rfl⟩ := hk
  exact even_transCount f hf

private lemma spectrum_gap :
    (counts 12) ⊂ Set.Icc (sInf (counts 12)) (sSup (counts 12)) := by
  have hb := counts_finite.bddAbove
  have ha := counts_finite.bddBelow
  refine ⟨fun _ hk => ⟨csInf_le ha hk, le_csSup hb hk⟩, ?_⟩
  intro hall
  have hgap {x y : ℕ} (hx : x ∈ counts 12) (hy : y ∈ counts 12) (hxy : x < y) : False := by
    have hg : x + 1 ∈ Set.Icc (sInf (counts 12)) (sSup (counts 12)) :=
      ⟨(csInf_le ha hx).trans (Nat.le_succ x), hxy.trans_le (le_csSup hb hy)⟩
    have hex := (Nat.dvd_iff_mod_eq_zero).mp (counts_even hx)
    have heg := (Nat.dvd_iff_mod_eq_zero).mp (counts_even (hall hg))
    omega
  have hx : transCount 12 (square (twist id)) ∈ counts 12 := ⟨_, identity_square, rfl⟩
  have hy : transCount 12 (square (twist Fin.rev)) ∈ counts 12 := ⟨_, reverse_square, rfl⟩
  rcases lt_or_gt_of_ne distinct_counts with h | h
  · exact hgap hx hy h
  · exact hgap hy hx h

private lemma spectrum_strict :
    a 12 < sSup (counts 12) - sInf (counts 12) + 1 := by
  have h := Set.ncard_lt_ncard spectrum_gap
  rw [Set.ncard_Icc_nat] at h
  have hx : transCount 12 (square (twist id)) ∈ counts 12 := ⟨_, identity_square, rfl⟩
  have hbounds := (csInf_le counts_finite.bddBelow hx).trans (le_csSup counts_finite.bddAbove hx)
  unfold a
  omega

end Proof_S_oeis_a345370

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345370.main) := by
  exact ne_of_lt Proof_S_oeis_a345370.spectrum_strict
