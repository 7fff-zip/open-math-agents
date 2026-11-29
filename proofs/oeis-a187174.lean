import OMAStatements.S_oeis_a187174

/-!
# OEIS A187174

Source: https://oeis.org/A187174 (OEIS Foundation, CC BY-SA 4.0).
Sequence and empirical bc: R. H. Hardin.
Generating function conjecture: Colin Barker.
The formal statement and grid conventions are from the submission by @jleguina.
Proof: @grp06.
-/

namespace A187174Proof

open OMA.S_oeis_a187174
open Finset
open scoped BigOperators

private abbrev ca := Fin 4 × Fin 4 × Fin 4

private def cd (j : Fin 4) : ℤ × ℤ := moves.get (show Fin moves.length from j)

private theorem bi (j : Fin 4) : cd j ∈ moves := List.get_mem _ _

private theorem ag : Function.Injective cd := by decide

private noncomputable def bb (d : ℤ × ℤ) (h : d ∈ moves) : Fin 4 :=
  Classical.choose (List.mem_iff_get.mp h)

private theorem af (d : ℤ × ℤ) (h : d ∈ moves) :
    cd (bb d h) = d :=
  Classical.choose_spec (List.mem_iff_get.mp h)

private def bp (w : ca) : Fin 4 → ℤ × ℤ :=
  ![0, cd w.1, cd w.1 + cd w.2.1, cd w.1 + cd w.2.1 + cd w.2.2]

private def cc (w : ca) : Prop := Function.Injective (bp w)

private instance : DecidablePred cc := fun w =>
  inferInstanceAs (Decidable (Function.Injective (bp w)))

private abbrev bf := {w : ca // cc w}

private def bv (f : Fin 4 → ℤ) : ℤ := min (min (min (f 0) (f 1)) (f 2)) (f 3)
private def bx (f : Fin 4 → ℤ) : ℤ := max (max (max (f 0) (f 1)) (f 2)) (f 3)
private def ce (f : Fin 4 → ℤ) : ℕ := (bx f - bv f).toNat

private theorem bh (f : Fin 4 → ℤ) (i : Fin 4) : bv f ≤ f i := by
  fin_cases i
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

private theorem bg (f : Fin 4 → ℤ) (i : Fin 4) : f i ≤ bx f := by
  fin_cases i
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

private theorem bd (f : Fin 4 → ℤ) : (ce f : ℤ) = bx f - bv f := by
  have h := (bh f 0).trans (bg f 0)
  exact Int.toNat_of_nonneg (by omega)

private def bl (w : ca) (i : Fin 4) : ℤ := (bp w i).1
private def bm (w : ca) (i : Fin 4) : ℤ := (bp w i).2
private def bz (w : ca) : ℕ := ce (bl w)
private def bo (w : ca) : ℕ := ce (bm w)

private theorem ad {n : ℕ} (f : Fin 4 → ℤ)
    (t : Fin (n - ce f)) (i : Fin 4) :
    0 ≤ (t.val : ℤ) + f i - bv f ∧ (t.val : ℤ) + f i - bv f < n := by
  have ht := t.isLt
  have hlo := bh f i
  have hhi := bg f i
  have hs := bd f
  omega

private def ae {n : ℕ} (f : Fin 4 → ℤ)
    (t : Fin (n - ce f)) (i : Fin 4) : Fin n :=
  ⟨((t.val : ℤ) + f i - bv f).toNat, by
    have h := ad f t i
    omega⟩

private theorem aa {n : ℕ} (f : Fin 4 → ℤ)
    (t : Fin (n - ce f)) (i : Fin 4) :
    ((ae f t i).val : ℤ) = (t.val : ℤ) + f i - bv f :=
  Int.toNat_of_nonneg (ad f t i).1

private theorem am {n : ℕ} (f : Fin 4 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) :
    0 ≤ b + bv f ∧ (b + bv f).toNat < n - ce f := by
  have hlo (i : Fin 4) : -b ≤ f i := by have hi := (h i).1; omega
  have hhi (i : Fin 4) : f i ≤ (n : ℤ) - b - 1 := by have hi := (h i).2; omega
  have hl : -b ≤ bv f := le_min (le_min (le_min (hlo 0) (hlo 1)) (hlo 2)) (hlo 3)
  have hu : bx f ≤ (n : ℤ) - b - 1 :=
    max_le (max_le (max_le (hhi 0) (hhi 1)) (hhi 2)) (hhi 3)
  have hs := bd f
  omega

private def bq {n : ℕ} (f : Fin 4 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) : Fin (n - ce f) :=
  ⟨(b + bv f).toNat, (am f b h).2⟩

private theorem ar {n : ℕ} (f : Fin 4 → ℤ) (b : ℤ)
    (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) :
    ((bq f b h).val : ℤ) = b + bv f :=
  Int.toNat_of_nonneg (am f b h).1

private abbrev av (n : ℕ) :=
  Σ w : bf, Fin (n - bz w.val) × Fin (n - bo w.val)

private abbrev bt (n : ℕ) := {p : Fin 4 → Fin n × Fin n // IsTour n 4 p}

private def cb {n : ℕ} (s : av n) (i : Fin 4) : Fin n × Fin n :=
  (ae (bl s.1.val) s.2.1 i, ae (bm s.1.val) s.2.2 i)

private def bw {n : ℕ} (s : av n) : ℤ × ℤ :=
  ((s.2.1.val : ℤ) - bv (bl s.1.val), (s.2.2.val : ℤ) - bv (bm s.1.val))

private theorem aw {n : ℕ} (s : av n) (i : Fin 4) :
    toZ (cb s i) = bw s + bp s.1.val i := by
  apply Prod.ext
  · change ((ae (bl s.1.val) s.2.1 i).val : ℤ) =
      (s.2.1.val : ℤ) - bv (bl s.1.val) + bl s.1.val i
    calc
      _ = (s.2.1.val : ℤ) + bl s.1.val i - bv (bl s.1.val) :=
        aa (bl s.1.val) s.2.1 i
      _ = _ := by ring
  · change ((ae (bm s.1.val) s.2.2 i).val : ℤ) =
      (s.2.2.val : ℤ) - bv (bm s.1.val) + bm s.1.val i
    calc
      _ = (s.2.2.val : ℤ) + bm s.1.val i - bv (bm s.1.val) :=
        aa (bm s.1.val) s.2.2 i
      _ = _ := by ring

private theorem ak {n : ℕ} : Function.Injective (@toZ n) := by
  intro q r h
  apply Prod.ext
  · apply Fin.ext
    have hx : (q.1.val : ℤ) = r.1.val := congrArg Prod.fst h
    omega
  · apply Fin.ext
    have hy : (q.2.val : ℤ) = r.2.val := congrArg Prod.snd h
    omega

private theorem ay (i j : Fin 4) :
    j.val = i.val + 1 →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ba₁ {n : ℕ} (s : av n) :
    toZ (cb s 1) - toZ (cb s 0) = cd s.1.val.1 := by
  rw [aw, aw]
  change (bw s + cd s.1.val.1) - (bw s + 0) = cd s.1.val.1
  abel

private theorem ba₂ {n : ℕ} (s : av n) :
    toZ (cb s 2) - toZ (cb s 1) = cd s.1.val.2.1 := by
  rw [aw, aw]
  change (bw s + (cd s.1.val.1 + cd s.1.val.2.1)) -
    (bw s + cd s.1.val.1) = cd s.1.val.2.1
  abel

private theorem ba₃ {n : ℕ} (s : av n) :
    toZ (cb s 3) - toZ (cb s 2) = cd s.1.val.2.2 := by
  rw [aw, aw]
  change (bw s + (cd s.1.val.1 + cd s.1.val.2.1 + cd s.1.val.2.2)) -
    (bw s + (cd s.1.val.1 + cd s.1.val.2.1)) = cd s.1.val.2.2
  abel

private def br {n : ℕ} (s : av n) : bt n := ⟨cb s, by
  constructor
  · intro i j h
    have hz := congrArg toZ h
    rw [aw, aw] at hz
    exact s.1.property (add_left_cancel hz)
  · intro i j h
    rcases ay i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ba₁]; exact bi _
    · rw [ba₂]; exact bi _
    · rw [ba₃]; exact bi _⟩

private theorem ac {n : ℕ} : Function.Injective (@br n) := by
  intro s t h
  have he (i : Fin 4) : toZ (cb s i) = toZ (cb t i) :=
    congrArg (fun p : bt n => toZ (p.val i)) h
  have h₁ : s.1.val.1 = t.1.val.1 := ag (by
    rw [← ba₁ s, ← ba₁ t, he 0, he 1])
  have h₂ : s.1.val.2.1 = t.1.val.2.1 := ag (by
    rw [← ba₂ s, ← ba₂ t, he 1, he 2])
  have h₃ : s.1.val.2.2 = t.1.val.2.2 := ag (by
    rw [← ba₃ s, ← ba₃ t, he 2, he 3])
  have hw : s.1 = t.1 := Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))
  have hb := he 0
  rw [aw, aw] at hb
  have hs (u : av n) : bp u.1.val 0 = 0 := rfl
  simp only [hs, add_zero] at hb
  clear h he h₁ h₂ h₃
  obtain ⟨w, u⟩ := s
  obtain ⟨v, z⟩ := t
  change w = v at hw
  subst v
  have hx := congrArg Prod.fst hb
  have hy := congrArg Prod.snd hb
  change (u.1.val : ℤ) - bv (bl w.val) =
    (z.1.val : ℤ) - bv (bl w.val) at hx
  change (u.2.val : ℤ) - bv (bm w.val) =
    (z.2.val : ℤ) - bv (bm w.val) at hy
  have hu : u = z := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  subst z
  rfl

private noncomputable def bs {n : ℕ} (p : bt n) : ca :=
  (bb _ (p.property.2 0 1 rfl), bb _ (p.property.2 1 2 rfl),
    bb _ (p.property.2 2 3 rfl))

private theorem ap {n : ℕ} (p : bt n) (i : Fin 4) :
    toZ (p.val i) = toZ (p.val 0) + bp (bs p) i := by
  have h₁ : toZ (p.val 1) = toZ (p.val 0) + cd (bs p).1 := by
    change _ = _ + cd (bb _ (p.property.2 0 1 rfl))
    rw [af]
    abel
  have h₂ : toZ (p.val 2) = toZ (p.val 1) + cd (bs p).2.1 := by
    change _ = _ + cd (bb _ (p.property.2 1 2 rfl))
    rw [af]
    abel
  have h₃ : toZ (p.val 3) = toZ (p.val 2) + cd (bs p).2.2 := by
    change _ = _ + cd (bb _ (p.property.2 2 3 rfl))
    rw [af]
    abel
  fin_cases i
  · change toZ (p.val 0) = toZ (p.val 0) + 0
    exact (add_zero _).symm
  · exact h₁
  · change toZ (p.val 2) = toZ (p.val 0) + (cd (bs p).1 + cd (bs p).2.1)
    rw [h₂, h₁]
    abel
  · change toZ (p.val 3) = toZ (p.val 0) +
      (cd (bs p).1 + cd (bs p).2.1 + cd (bs p).2.2)
    rw [h₃, h₂, h₁]
    abel

private theorem au {n : ℕ} (p : bt n) : cc (bs p) := by
  intro i j h
  apply p.property.1
  apply ak
  rw [ap p i, ap p j, h]

private theorem aq {n : ℕ} (q : Fin n) : 0 ≤ (q.val : ℤ) ∧ (q.val : ℤ) < n := by
  have h := q.isLt
  omega

private theorem ah {n : ℕ} (p : bt n) (i : Fin 4) :
    0 ≤ (toZ (p.val 0)).1 + bl (bs p) i ∧
      (toZ (p.val 0)).1 + bl (bs p) i < n := by
  have h : ((p.val i).1.val : ℤ) = (toZ (p.val 0)).1 + bl (bs p) i :=
    congrArg Prod.fst (ap p i)
  rw [← h]
  exact aq (p.val i).1

private theorem ai {n : ℕ} (p : bt n) (i : Fin 4) :
    0 ≤ (toZ (p.val 0)).2 + bm (bs p) i ∧
      (toZ (p.val 0)).2 + bm (bs p) i < n := by
  have h : ((p.val i).2.val : ℤ) = (toZ (p.val 0)).2 + bm (bs p) i :=
    congrArg Prod.snd (ap p i)
  rw [← h]
  exact aq (p.val i).2

private noncomputable def bn {n : ℕ} (p : bt n) : av n :=
  ⟨⟨bs p, au p⟩,
    bq (bl (bs p)) (toZ (p.val 0)).1 (ah p),
    bq (bm (bs p)) (toZ (p.val 0)).2 (ai p)⟩

private theorem ao {n : ℕ} (p : bt n) : bw (bn p) = toZ (p.val 0) := by
  apply Prod.ext
  · change ((bq (bl (bs p)) (toZ (p.val 0)).1 (ah p)).val : ℤ) -
      bv (bl (bs p)) = (toZ (p.val 0)).1
    rw [ar, add_sub_cancel_right]
  · change ((bq (bm (bs p)) (toZ (p.val 0)).2 (ai p)).val : ℤ) -
      bv (bm (bs p)) = (toZ (p.val 0)).2
    rw [ar, add_sub_cancel_right]

private theorem al {n : ℕ} (p : bt n) : br (bn p) = p := by
  apply Subtype.ext
  funext i
  apply ak
  change toZ (cb (bn p) i) = toZ (p.val i)
  rw [aw, ao, ap p i]
  rfl

private noncomputable def be (n : ℕ) : bt n ≃ av n where
  toFun := bn
  invFun := br
  left_inv := al
  right_inv s := ac (al (br s))

private def an (n : ℕ) : ℕ :=
  ∑ w : bf, (n - bz w.val) * (n - bo w.val)

private theorem bu (n : ℕ) : a n = an n := by
  calc
    a n = Fintype.card (bt n) := (Fintype.card_subtype (IsTour n 4)).symm
    _ = Fintype.card (av n) := Fintype.card_congr (be n)
    _ = an n := by simp only [an, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin]

/- The only finite computation enumerates triples of cd indices. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem az : ∀ w : bf, bz w.val ≤ 6 ∧ bo w.val ≤ 6 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem bk :
    Fintype.card bf = 36 ∧
    (∑ w : bf, (bz w.val + bo w.val)) = 260 ∧
    (∑ w : bf, bz w.val * bo w.val) = 440 := by
  decide

private theorem bc (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 36 * n ^ 2 - 260 * n + 440 := by
  obtain ⟨hc, hl, hk⟩ := bk
  have hl' : (∑ w : bf, ((bz w.val : ℤ) + bo w.val)) = 260 := by
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℤ)) hl
  have hk' : (∑ w : bf, (bz w.val : ℤ) * bo w.val) = 440 := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℤ)) hk
  rw [bu, an, Nat.cast_sum]
  calc
    _ = ∑ w : bf, ((n : ℤ) ^ 2 -
          ((bz w.val : ℤ) + bo w.val) * n + (bz w.val : ℤ) * bo w.val) := by
      apply Finset.sum_congr rfl
      intro w _
      have hw : bz w.val ≤ n := (az w).1.trans (by omega)
      have hh : bo w.val ≤ n := (az w).2.trans (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hw, Nat.cast_sub hh]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, hc, hl', hk']
      norm_num [nsmul_eq_mul]

private def aj : Fin 9 → ℕ := ![0, 0, 0, 0, 8, 48, 176, 384, 664]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ax (n : Fin 9) : an n.val = aj n := by
  fin_cases n <;> decide

private theorem bj (n : Fin 9) : a n.val = aj n :=
  (bu n.val).trans (ax n)

private theorem ab :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 =
      8 * PowerSeries.X ^ 4 *
        (1 + 3 * PowerSeries.X + 7 * PowerSeries.X ^ 2 -
          PowerSeries.X ^ 3 - PowerSeries.X ^ 4) := by
  let X : PowerSeries ℤ := PowerSeries.X
  let C : ℤ →+* PowerSeries ℤ := PowerSeries.C
  let p : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have left : p * (1 - X) ^ 3 =
      p - C 3 * (p * X ^ 1) + C 3 * (p * X ^ 2) - p * X ^ 3 := by
    dsimp only [C]
    simp only [map_ofNat]
    ring
  have right : 8 * X ^ 4 * (1 + 3 * X + 7 * X ^ 2 - X ^ 3 - X ^ 4) =
      C 8 * X ^ 4 + C 24 * X ^ 5 + C 56 * X ^ 6 - C 8 * X ^ 7 - C 8 * X ^ 8 := by
    dsimp only [C]
    simp only [map_ofNat]
    ring
  change p * (1 - X) ^ 3 = _
  rw [left, right]
  apply PowerSeries.ext
  intro d
  dsimp only [p, C, X]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hd : d ≤ 8
  · have h0 : a 0 = 0 := bj 0
    have h1 : a 1 = 0 := bj 1
    have h2 : a 2 = 0 := bj 2
    have h3 : a 3 = 0 := bj 3
    have h4 : a 4 = 8 := bj 4
    have h5 : a 5 = 48 := bj 5
    have h6 : a 6 = 176 := bj 6
    have h7 : a 7 = 384 := bj 7
    have h8 : a 8 = 664 := bj 8
    interval_cases d <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  · have h1 : 1 ≤ d := by omega
    have h2 : 2 ≤ d := by omega
    have h3 : 3 ≤ d := by omega
    have h4 : d ≠ 4 := by omega
    have h5 : d ≠ 5 := by omega
    have h6 : d ≠ 6 := by omega
    have h7 : d ≠ 7 := by omega
    have h8 : d ≠ 8 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_neg h4, if_neg h5,
      if_neg h6, if_neg h7, if_neg h8, add_zero, sub_zero]
    rw [bc d (by omega), bc (d - 1) (by omega),
      bc (d - 2) (by omega), bc (d - 3) (by omega),
      Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    ring

end A187174Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a187174.main :=
  ⟨A187174Proof.bc, A187174Proof.ab⟩
