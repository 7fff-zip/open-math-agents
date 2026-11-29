import OMAStatements.S_oeis_a336764

namespace OMA.P_oeis_a336764

open OMA.S_oeis_a336764 Finset
open scoped BigOperators

noncomputable section

private def squares {N : ℕ} (L : Fin N → Fin N → Fin N) :
    Finset (Finset (Fin N) × Finset (Fin N)) :=
  ((univ.powersetCard 3) ×ˢ (univ.powersetCard 3)).filter fun p =>
    ((p.1 ×ˢ p.2).image fun q => L q.1 q.2).card = 3

private theorem mem_squares {N : ℕ} {L : Fin N → Fin N → Fin N}
    {p : Finset (Fin N) × Finset (Fin N)} :
    p ∈ squares L ↔ p.1.card = 3 ∧ p.2.card = 3 ∧
      ((p.1 ×ˢ p.2).image fun q => L q.1 q.2).card = 3 := by
  simp [squares, and_assoc]

private theorem row_symbols {N : ℕ} {L : Fin N → Fin N → Fin N} (h : IsLatin L)
    {p : Finset (Fin N) × Finset (Fin N)} (hp : p ∈ squares L)
    {i : Fin N} (hi : i ∈ p.1) :
    p.2.image (L i) = (p.1 ×ˢ p.2).image (fun q => L q.1 q.2) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, rfl⟩
  · rw [card_image_of_injective _ (h.1 i), (mem_squares.mp hp).2.1,
      (mem_squares.mp hp).2.2]

private theorem col_symbols {N : ℕ} {L : Fin N → Fin N → Fin N} (h : IsLatin L)
    {p : Finset (Fin N) × Finset (Fin N)} (hp : p ∈ squares L)
    {j : Fin N} (hj : j ∈ p.2) :
    p.1.image (fun i => L i j) = (p.1 ×ˢ p.2).image (fun q => L q.1 q.2) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, rfl⟩
  · rw [card_image_of_injective _ (h.2 j), (mem_squares.mp hp).1,
      (mem_squares.mp hp).2.2]

private theorem three_orbit {α : Type*} [DecidableEq α] {s : Finset α} {f : α → α}
    (hs : s.card = 3) (hf : Function.Injective f) (hn : ∀ x, f x ≠ x)
    (hc : ∀ x ∈ s, f x ∈ s) {i : α} (hi : i ∈ s) :
    s = {i, f i, f (f i)} := by
  have hfi := hc i hi
  have hffi := hc (f i) hfi
  have h₂ : f (f i) ≠ i := by
    intro he
    have hcard : ({i, f i} : Finset α).card = 2 := by simp [Ne.symm (hn i)]
    have hns : ¬ s ⊆ ({i, f i} : Finset α) := fun hh => by
      have := card_le_card hh
      omega
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hns
    have hsz : s = {i, f i, z} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset, hi, hfi, hz]
      · obtain ⟨hzi, hzf⟩ : z ≠ i ∧ z ≠ f i := by simpa using hz'
        rw [hs, card_eq_three.mpr ⟨i, f i, z, Ne.symm (hn i), hzi.symm, hzf.symm, rfl⟩]
    have hzmem := hc z hz
    rw [hsz] at hzmem
    simp only [mem_insert, mem_singleton] at hzmem
    rcases hzmem with hzmem | hzmem | hzmem
    · exact hz' (by simp [hf (hzmem.trans he.symm)])
    · exact hz' (by simp [hf hzmem])
    · exact hn z hzmem
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset, hi, hfi, hffi]
  · rw [hs, card_eq_three.mpr
      ⟨i, f i, f (f i), (hn i).symm, h₂.symm, (hn (f i)).symm, rfl⟩]

/-- Reading one column and matching its symbols in the other gives a fixed-point-free
permutation. The orbit through the specified row determines all three rows. -/
private theorem square_unique {N : ℕ} {L : Fin N → Fin N → Fin N} (h : IsLatin L)
    {p q : Finset (Fin N) × Finset (Fin N)} (hp : p ∈ squares L) (hq : q ∈ squares L)
    {i j k : Fin N} (hi : i ∈ p.1) (hi' : i ∈ q.1)
    (hj : j ∈ p.2) (hj' : j ∈ q.2) (hk : k ∈ p.2) (hk' : k ∈ q.2)
    (hjk : j ≠ k) : p = q := by
  let e := Equiv.ofBijective (fun x => L x j)
    ⟨h.2 j, Finite.surjective_of_injective (h.2 j)⟩
  let f := fun x => e.symm (L x k)
  have hf : Function.Injective f := e.symm.injective.comp (h.2 k)
  have hstep (x) : L (f x) j = L x k := e.apply_symm_apply _
  have hn (x) : f x ≠ x := by
    intro he
    have hh := hstep x
    rw [he] at hh
    exact hjk (h.1 x hh)
  have closed {r : Finset (Fin N) × Finset (Fin N)} (hr : r ∈ squares L)
      (hrj : j ∈ r.2) (hrk : k ∈ r.2) (x) (hx : x ∈ r.1) : f x ∈ r.1 := by
    have hm : L x k ∈ (r.1 ×ˢ r.2).image (fun y => L y.1 y.2) :=
      mem_image.mpr ⟨(x,k), mem_product.mpr ⟨hx,hrk⟩, rfl⟩
    rw [← col_symbols h hr hrj] at hm
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    rwa [h.2 j (he.trans (hstep x).symm)] at hy
  have hr : p.1 = q.1 :=
    (three_orbit (mem_squares.mp hp).1 hf hn (closed hp hj hk) hi).trans
      (three_orbit (mem_squares.mp hq).1 hf hn (closed hq hj' hk') hi').symm
  have hsym := (col_symbols h hp hj).symm.trans
    ((congrArg (fun s : Finset (Fin N) => s.image (fun x => L x j)) hr).trans
      (col_symbols h hq hj'))
  have him := (row_symbols h hp hi).trans (hsym.trans (row_symbols h hq hi').symm)
  refine Prod.ext hr ?_
  ext x
  constructor
  · intro hx
    have hm : L i x ∈ q.2.image (L i) := him ▸ mem_image_of_mem (L i) hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    rwa [h.1 i he] at hy
  · intro hx
    have hm : L i x ∈ p.2.image (L i) := him.symm ▸ mem_image_of_mem (L i) hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    rwa [h.1 i he] at hy

/-- A choice of a row and two distinct ordered columns. -/
private def slots {N : ℕ} (R C : Finset (Fin N)) :=
  R ×ˢ C.sigma (fun j => C.erase j)

private theorem mem_slots {N : ℕ} {R C : Finset (Fin N)}
    {t : Fin N × (Σ _ : Fin N, Fin N)} :
    t ∈ slots R C ↔ t.1 ∈ R ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C ∧ t.2.2 ≠ t.2.1 := by
  simp only [slots, mem_product, mem_sigma, mem_erase]; tauto

private theorem card_slots {N : ℕ} (R C : Finset (Fin N)) :
    (slots R C).card = R.card * (C.card * (C.card - 1)) := by
  rw [slots, card_product, card_sigma]
  congr 1
  calc
    ∑ j ∈ C, (C.erase j).card = ∑ _j ∈ C, (C.card - 1) :=
      sum_congr rfl fun _ hj => card_erase_of_mem hj
    _ = _ := by simp

private def incidences {N : ℕ} (L : Fin N → Fin N → Fin N) :=
  (squares L).sigma fun p => slots p.1 p.2

private theorem card_incidences {N : ℕ} (L : Fin N → Fin N → Fin N) :
    (incidences L).card = 18 * subsquares3 L := by
  rw [incidences, card_sigma]
  calc
    ∑ p ∈ squares L, (slots p.1 p.2).card = ∑ _p ∈ squares L, 18 := by
      apply sum_congr rfl
      intro p hp
      rw [card_slots, (mem_squares.mp hp).1, (mem_squares.mp hp).2.1]
    _ = _ := by
      simp [Nat.mul_comm, squares, subsquares3]

private theorem projection_mem {N : ℕ} {L : Fin N → Fin N → Fin N}
    {z} (hz : z ∈ incidences L) :
    z.2 ∈ slots (univ : Finset (Fin N)) univ := by
  have ht := mem_slots.mp (mem_sigma.mp hz).2
  exact mem_slots.mpr ⟨mem_univ _, mem_univ _, mem_univ _, ht.2.2.2⟩

private theorem projection_inj {N : ℕ} {L : Fin N → Fin N → Fin N} (h : IsLatin L) :
    Set.InjOn (fun z => z.2) (incidences L : Set ((Σ _ : Finset (Fin N) × Finset (Fin N), Fin N × (Σ _ : Fin N, Fin N)))) := by
  rintro ⟨p, t⟩ hp ⟨q, u⟩ hq (he : t = u)
  subst u
  have hp' := mem_sigma.mp hp
  have hq' := mem_sigma.mp hq
  have ht := mem_slots.mp hp'.2
  have hu := mem_slots.mp hq'.2
  have hpq : p = q := square_unique h hp'.1 hq'.1 ht.1 hu.1 ht.2.1 hu.2.1
    ht.2.2.1 hu.2.2.1 ht.2.2.2.symm
  subst q
  rfl

private theorem upper {N : ℕ} {L : Fin N → Fin N → Fin N} (h : IsLatin L) :
    18 * subsquares3 L ≤ N * (N * (N - 1)) := by
  have hc := card_le_card_of_injOn (fun z => z.2)
    (fun _ hz => projection_mem (L := L) hz) (projection_inj h)
  rwa [card_incidences, card_slots, card_univ, Fintype.card_fin] at hc


/-- In the addition table, any row and two distinct columns lie in a subsquare
built from two translates of the line in the direction of the column difference. -/
private theorem addition_saturates (n : ℕ) :
    ∃ L : Fin (3 ^ n) → Fin (3 ^ n) → Fin (3 ^ n), IsLatin L ∧
      18 * subsquares3 L = 3 ^ n * (3 ^ n * (3 ^ n - 1)) := by
  let V := Fin n → ZMod 3
  let e : Fin (3 ^ n) ≃ V := Fintype.equivOfCardEq (by simp [V, ZMod.card])
  let L : Fin (3 ^ n) → Fin (3 ^ n) → Fin (3 ^ n) := fun x y =>
    e.symm (e x + e y)
  have hL : IsLatin L := by
    constructor
    · intro i x y h
      exact e.injective (add_left_cancel (e.symm.injective h))
    · intro j x y h
      exact e.injective (add_right_cancel (e.symm.injective h))
  have onto (t) (ht : t ∈ slots (univ : Finset (Fin (3 ^ n))) univ) :
      ∃ z, ∃ _ : z ∈ incidences L, z.2 = t := by
    rcases t with ⟨i, j, k⟩
    have hjk : k ≠ j := (mem_slots.mp ht).2.2.2
    let d : V := e k - e j
    have hd : d ≠ 0 := fun he => hjk (e.injective (sub_eq_zero.mp he))
    let line (x : V) : Finset (Fin (3 ^ n)) :=
      univ.image (fun c : ZMod 3 => e.symm (x + c • d))
    have lc (x : V) : (line x).card = 3 := by
      change (univ.image (fun c : ZMod 3 => e.symm (x + c • d))).card = 3
      rw [card_image_of_injective]
      · simp [ZMod.card]
      · intro c c' he
        exact smul_left_injective (ZMod 3) hd (add_left_cancel (e.symm.injective he))
    have lm (x : V) (c : ZMod 3) : e.symm (x + c • d) ∈ line x :=
      mem_image_of_mem _ (mem_univ c)
    let p := (line (e i), line (e j))
    let s := (p.1 ×ˢ p.2).image (fun q => L q.1 q.2)
    have hi : i ∈ p.1 := by simpa [p] using lm (e i) 0
    have hj : j ∈ p.2 := by simpa [p] using lm (e j) 0
    have hk : k ∈ p.2 := by simpa [p, d, add_sub_cancel] using lm (e j) 1
    have hs : s ⊆ line (e i + e j) := by
      intro x hx
      obtain ⟨⟨r,c⟩, hrc, rfl⟩ := mem_image.mp hx
      obtain ⟨hr, hc⟩ := mem_product.mp hrc
      obtain ⟨u, _, rfl⟩ := mem_image.mp hr
      obtain ⟨v, _, rfl⟩ := mem_image.mp hc
      have he : (e i + u • d) + (e j + v • d) = (e i + e j) + (u + v) • d := by
        rw [add_smul]
        abel
      simpa only [L, Equiv.apply_symm_apply, he] using lm (e i + e j) (u + v)
    have hrow : p.2.image (L i) ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨(i,y), mem_product.mpr ⟨hi,hy⟩, rfl⟩
    have hlo := card_le_card hrow
    have hhi := card_le_card hs
    rw [card_image_of_injective _ (hL.1 i), show p.2.card = 3 from lc _] at hlo
    rw [lc] at hhi
    have hp : p ∈ squares L := mem_squares.mpr ⟨lc _, lc _, by change s.card = 3; omega⟩
    exact ⟨⟨p, (i, ⟨j,k⟩)⟩, mem_sigma.mpr ⟨hp, mem_slots.mpr ⟨hi,hj,hk,hjk⟩⟩, rfl⟩
  have hc := card_bij (fun z _ => z.2) (fun _ hz => projection_mem (L := L) hz)
    (fun _ hx _ hy he => projection_inj hL hx hy he) onto
  rw [card_incidences, card_slots, card_univ, Fintype.card_fin] at hc
  exact ⟨L, hL, hc⟩

private theorem exact_count (n : ℕ) :
    18 * a (3 ^ n) = 3 ^ n * (3 ^ n * (3 ^ n - 1)) := by
  obtain ⟨L, hL, he⟩ := addition_saturates n
  have hm : subsquares3 L ∈
      {k | ∃ T : Fin (3 ^ n) → Fin (3 ^ n) → Fin (3 ^ n), IsLatin T ∧ subsquares3 T = k} :=
    ⟨L, hL, rfl⟩
  have hub : ∀ k ∈
      {k | ∃ T : Fin (3 ^ n) → Fin (3 ^ n) → Fin (3 ^ n), IsLatin T ∧ subsquares3 T = k},
      k ≤ subsquares3 L := by
    rintro k ⟨T, hT, rfl⟩
    have := upper hT
    omega
  have ha : a (3 ^ n) = subsquares3 L := by
    exact le_antisymm (csSup_le ⟨_, hm⟩ hub) (le_csSup ⟨_, hub⟩ hm)
  rwa [ha]

private theorem count_polynomial (n : ℕ) :
    18 * a (3 ^ n) + (3 ^ n)^2 = (3 ^ n)^3 := by
  have hp : 1 ≤ (3 : ℕ)^n := Nat.one_le_pow _ _ (by decide)
  rw [exact_count, pow_two]
  rw [← Nat.mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  ring

end

end OMA.P_oeis_a336764

theorem OMA.solution : type_of% @OMA.S_oeis_a336764.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  have hsmall := OMA.P_oeis_a336764.count_polynomial m
  have hlarge := OMA.P_oeis_a336764.count_polynomial (m + 1)
  have hpow : (27 : ℕ)^m = (3^m)^3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  rw [hpow]
  change OMA.S_oeis_a336764.a (3 ^ (m + 1)) = _
  rw [pow_succ (3 : ℕ) m] at hlarge ⊢
  nlinarith only [hsmall, hlarge]
