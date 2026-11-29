import OMAStatements.S_mo_308839

/-!
Gölz and Yaghoubizade prove the stronger EF1 result for two couples.
For the additive bound, order the goods by the first valuation and pair
neighbors. Every choice of one good per pair obeys the first bound.
For the other three valuations, a fractional sign vector can move in
three free coordinates until it hits a boundary without lowering a score.
With two fractional coordinates left, four sign choices suffice, allowing
an exchange of the two bundles on the already integral coordinates.
-/
namespace MO308839

def corner (t a b : ℝ) (j : Fin 4) : ℝ :=
  (![t + a + b, t + a - b, t - a + b, t - a - b] : Fin 4 → ℝ) j

private theorem good_positive_corner {x y t a b : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hxy : 1 ≤ x + y) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hfeas : 0 ≤ t + x * a + y * b) : -1 ≤ corner t a b 0 := by
  change -1 ≤ t + a + b
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a + 1 by linarith),
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ b + 1 by linarith)]

private theorem integral_part_ge {x y t a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hfeas : 0 ≤ t + x * a + y * b) : -1 ≤ t := by
  linarith [mul_le_of_le_one_right hx ha, mul_le_of_le_one_right hy hb]

private theorem positive_corner_is_only_bad {x y t a b : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ht : -1 ≤ t) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hfeas : 0 ≤ t + x * a + y * b)
    (hbad : corner t a b 0 < -1) (j : Fin 4) (hj : j ≠ 0) : -1 ≤ corner t a b j := by
  change t + a + b < -1 at hbad
  have hxa : x * a ≤ a + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ a + 1 by linarith), hx.1]
  have hyb : y * b ≤ b + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ b + 1 by linarith), hy.1]
  fin_cases j
  · exact False.elim (hj rfl)
  · change -1 ≤ t + a - b
    by_contra! h
    by_cases hb0 : 0 ≤ b
    · linarith [mul_le_of_le_one_left hb0 hy.2]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hy.1 (le_of_not_ge hb0)]
  · change -1 ≤ t - a + b
    by_contra! h
    by_cases ha0 : 0 ≤ a
    · linarith [mul_le_of_le_one_left ha0 hx.2]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hx.1 (le_of_not_ge ha0)]
  · change -1 ≤ t - a - b
    linarith

private theorem swap_good_of_two_bad {t a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) {i j : Fin 4} (hij : i ≠ j)
    (hi : corner t a b i < -1) (hj : corner t a b j < -1) (k : Fin 4) :
    -1 ≤ corner (-t) a b k := by
  have ha₀ : -1 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  have hb₀ : -1 ≤ b := hb.1
  have hb₁ : b ≤ 1 := hb.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [corner] <;> linarith

theorem round_two_normalized (t a b : Fin 3 → ℝ) (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ r, a r ∈ Set.Icc (-1 : ℝ) 1) (hb : ∀ r, b r ∈ Set.Icc (-1 : ℝ) 1)
    (hfeas : ∀ r, 0 ≤ t r + x * a r + y * b r) :
    (∃ j, ∀ r, -1 ≤ corner (t r) (a r) (b r) j) ∨
    (∃ j, ∀ r, -1 ≤ corner (-t r) (a r) (b r) j) := by
  classical
  by_cases hxy : 1 ≤ x + y
  · exact Or.inl ⟨0, fun r => good_positive_corner hx.2 hy.2 hxy (ha r).1 (hb r).1 (hfeas r)⟩
  have ht (r) : -1 ≤ t r := integral_part_ge hx.1 hy.1 (le_of_not_ge hxy) (ha r).2 (hb r).2 (hfeas r)
  by_cases hn : ∀ r, -1 ≤ corner (t r) (a r) (b r) 0
  · exact Or.inl ⟨0, hn⟩
  by_cases hfree : ∃ r, ∀ j, -1 ≤ corner (t r) (a r) (b r) j
  · obtain ⟨r₀, hr₀⟩ := hfree
    push Not at hn
    obtain ⟨r₁, hr₁⟩ := hn
    have hne : r₀ ≠ r₁ := fun h => not_lt_of_ge (hr₀ 0) (h ▸ hr₁)
    have hsingle (j : Fin 4) (hj : j ≠ 0) : -1 ≤ corner (t r₁) (a r₁) (b r₁) j :=
      positive_corner_is_only_bad hx hy (ht r₁) (ha r₁).1 (hb r₁).1 (hfeas r₁) hr₁ j hj
    by_cases h₁ : ∀ r, -1 ≤ corner (t r) (a r) (b r) 1
    · exact Or.inl ⟨1, h₁⟩
    by_cases h₂ : ∀ r, -1 ≤ corner (t r) (a r) (b r) 2
    · exact Or.inl ⟨2, h₂⟩
    push Not at h₁ h₂
    obtain ⟨r, hbad₁⟩ := h₁
    obtain ⟨s, hbad₂⟩ := h₂
    have hr₀' : r ≠ r₀ := fun h => not_lt_of_ge (hr₀ 1) (h ▸ hbad₁)
    have hs₀' : s ≠ r₀ := fun h => not_lt_of_ge (hr₀ 2) (h ▸ hbad₂)
    have hr₁' : r ≠ r₁ := fun h => not_lt_of_ge (hsingle 1 (by decide)) (h ▸ hbad₁)
    have hs₁' : s ≠ r₁ := fun h => not_lt_of_ge (hsingle 2 (by decide)) (h ▸ hbad₂)
    have heq : r = s := by
      have hfinite : ∀ i j r s : Fin 3, i ≠ j → r ≠ i → s ≠ i → r ≠ j → s ≠ j → r = s := by decide
      exact hfinite r₀ r₁ r s hne hr₀' hs₀' hr₁' hs₁'
    subst s
    change t r + a r - b r < -1 at hbad₁
    change t r - a r + b r < -1 at hbad₂
    exfalso
    linarith [ht r]
  · right
    by_contra! h
    let r : Fin 4 → Fin 3 := fun j => Classical.choose (h j)
    have hr (j : Fin 4) : corner (-t (r j)) (a (r j)) (b (r j)) j < -1 := Classical.choose_spec (h j)
    have hinj : Function.Injective r := by
      intro i j hsame
      by_contra hne
      apply hfree
      refine ⟨r i, fun k => ?_⟩
      have hi := hr i
      have hj := hr j
      rw [← hsame] at hj
      simpa only [neg_neg] using swap_good_of_two_bad (ha (r i)) (hb (r i)) hne hi hj k
    have hcard := Fintype.card_le_of_injective r hinj
    simp at hcard

def UnitSign (s : ℝ) : Prop := s = -1 ∨ s = 1

theorem UnitSign.mul {s t : ℝ} (hs : UnitSign s) (ht : UnitSign t) :
    UnitSign (s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [UnitSign]

private theorem corner_signs (j : Fin 4) :
    ∃ u v : ℝ, UnitSign u ∧ UnitSign v ∧ ∀ t a b, corner t a b j = t + u * a + v * b := by
  fin_cases j
  · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, fun _ _ _ => by simp [corner]⟩
  · exact ⟨1, -1, Or.inr rfl, Or.inl rfl, fun _ _ _ => by simp [corner, sub_eq_add_neg]⟩
  · exact ⟨-1, 1, Or.inl rfl, Or.inr rfl, fun _ _ _ => by simp [corner, sub_eq_add_neg]⟩
  · exact ⟨-1, -1, Or.inl rfl, Or.inl rfl, fun _ _ _ => by simp [corner, sub_eq_add_neg]⟩

private theorem orient (x : ℝ) : ∃ s, UnitSign s ∧ |x| * s = x := by
  by_cases h : 0 ≤ x
  · exact ⟨1, Or.inr rfl, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, Or.inl rfl, by simp [abs_of_nonpos (le_of_not_ge h)]⟩

private theorem oriented_bound {a s : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hs : UnitSign s) : s * a ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hs with rfl | rfl
  · exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  · simpa only [one_mul] using ha

theorem round_two (t a b : Fin 3 → ℝ) (x y : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (ha : ∀ r, a r ∈ Set.Icc (-1 : ℝ) 1) (hb : ∀ r, b r ∈ Set.Icc (-1 : ℝ) 1)
    (hfeas : ∀ r, 0 ≤ t r + x * a r + y * b r) :
    ∃ e u v : ℝ, UnitSign e ∧ UnitSign u ∧ UnitSign v ∧
      ∀ r, -1 ≤ e * t r + u * a r + v * b r := by
  obtain ⟨s, hs, hxs⟩ := orient x
  obtain ⟨z, hz, hyz⟩ := orient y
  have hx' : |x| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hy' : |y| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr hy⟩
  have hf (r : Fin 3) : 0 ≤ t r + |x| * (s * a r) + |y| * (z * b r) := by
    simpa only [← mul_assoc, hxs, hyz] using hfeas r
  have lift (e : ℝ) (he : UnitSign e) (j : Fin 4)
      (h : ∀ r, -1 ≤ corner (e * t r) (s * a r) (z * b r) j) :
      ∃ e u v : ℝ, UnitSign e ∧ UnitSign u ∧ UnitSign v ∧
        ∀ r, -1 ≤ e * t r + u * a r + v * b r := by
    obtain ⟨u, v, hu, hv, heq⟩ := corner_signs j
    refine ⟨e, u * s, v * z, he, hu.mul hs, hv.mul hz, fun r => ?_⟩
    simpa only [heq, ← mul_assoc] using h r
  rcases round_two_normalized t (fun r => s * a r) (fun r => z * b r) |x| |y| hx' hy'
    (fun r => oriented_bound (ha r) hs) (fun r => oriented_bound (hb r) hz) hf with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · exact lift 1 (Or.inr rfl) j (by simpa using hj)
  · exact lift (-1) (Or.inl rfl) j (by simpa using hj)

end MO308839

namespace MO308839

open Finset

noncomputable def fractional {α : Type*} [Fintype α] (x : α → ℝ) : Finset α := by
  classical
  exact univ.filter fun i => x i ∈ Set.Ioo (-1 : ℝ) 1

@[simp] theorem mem_fractional {α : Type*} [Fintype α] (x : α → ℝ) (i : α) :
    i ∈ fractional x ↔ x i ∈ Set.Ioo (-1 : ℝ) 1 := by
  classical
  simp [fractional]

private theorem three_direction (w : Fin 3 → Fin 3 → ℝ) :
    ∃ d : Fin 3 → ℝ, d ≠ 0 ∧ ∀ r, 0 ≤ ∑ j, d j * w r j := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun z r => ∑ j, z j * w r j
      map_add' := by
        intro x y
        funext r
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro c x
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply] }
  by_cases h : Function.Injective L
  · obtain ⟨d, hd⟩ := LinearMap.surjective_of_injective h (fun _ => 1)
    refine ⟨d, ?_, fun r => ?_⟩
    · intro hzero
      have he := congrFun hd (0 : Fin 3)
      rw [hzero, map_zero] at he
      norm_num at he
    · change 0 ≤ L d r
      rw [hd]
      exact zero_le_one
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨u, v, heq, hne⟩ := h
    refine ⟨u - v, sub_ne_zero.mpr hne, fun r => ?_⟩
    change 0 ≤ L (u - v) r
    rw [map_sub, heq, sub_self]
    exact le_rfl

private theorem extend_direction {α : Type*} [Fintype α] (v : Fin 3 → α → ℝ)
    (x : α → ℝ) (hc : 3 ≤ (fractional x).card) :
    ∃ d : α → ℝ, (∃ i, d i ≠ 0) ∧
      (∀ i, d i ≠ 0 → i ∈ fractional x) ∧
      ∀ r, 0 ≤ ∑ i, d i * v r i := by
  classical
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (fractional x) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hc
  let f : Fin 3 ↪ fractional x := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let e : Fin 3 ↪ α := f.trans (Function.Embedding.subtype _)
  obtain ⟨w, hw, hpos⟩ := three_direction fun r j => v r (e j)
  let d (i : α) : ℝ := ∑ j, if e j = i then w j else 0
  have hvalue (j : Fin 3) : d (e j) = w j := by
    simp [d, e.injective.eq_iff, sum_ite_eq']
  refine ⟨d, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! hall
      exact hw (funext hall)
    exact ⟨e j, by rw [hvalue]; exact hj⟩
  · intro i hi
    by_contra hb
    have hne (j : Fin 3) : e j ≠ i := fun he => hb (he ▸ (f j).property)
    exact hi (by simp [d, hne])
  · intro r
    unfold d
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simpa [sum_ite_eq] using hpos r

private noncomputable def stepSize (x d : ℝ) : ℝ :=
  if 0 < d then (1 - x) / d else (-1 - x) / d

private theorem stepSize_pos {x d : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hd : d ≠ 0) :
    0 < stepSize x d := by
  unfold stepSize
  split_ifs with h
  · exact div_pos (sub_pos.mpr hx.2) h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr hx.1) (lt_of_le_of_ne (le_of_not_gt h) hd)

private theorem step_le_bound {x d t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t)
    (h : d ≠ 0 → t ≤ stepSize x d) : x + t * d ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hd : d = 0
  · simpa [hd] using hx
  have hs := h hd
  unfold stepSize at hs
  by_cases hd' : 0 < d
  · rw [if_pos hd', le_div_iff₀ hd'] at hs
    exact ⟨by linarith [hx.1, mul_nonneg ht hd'.le], by linarith⟩
  · have hn := lt_of_le_of_ne (le_of_not_gt hd') hd
    rw [if_neg hd', le_div_iff_of_neg hn] at hs
    exact ⟨by linarith, by linarith [hx.2, mul_nonpos_of_nonneg_of_nonpos ht hn.le]⟩

private theorem hits_boundary {x d : ℝ} (hd : d ≠ 0) :
    x + stepSize x d * d = -1 ∨ x + stepSize x d * d = 1 := by
  unfold stepSize
  split_ifs
  · right
    rw [div_mul_cancel₀ _ hd]
    ring
  · left
    rw [div_mul_cancel₀ _ hd]
    ring

theorem sparse_step {α : Type*} [Fintype α] (v : Fin 3 → α → ℝ) (x : α → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hf : ∀ r, 0 ≤ ∑ i, x i * v r i)
    (hc : 3 ≤ (fractional x).card) :
    ∃ y : α → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ r, 0 ≤ ∑ i, y i * v r i) ∧ (fractional y).card < (fractional x).card := by
  classical
  obtain ⟨d, hn, hd, hpos⟩ := extend_direction v x hc
  let s : Finset α := univ.filter fun i => d i ≠ 0
  have hs (i : α) : i ∈ s ↔ d i ≠ 0 := by simp [s]
  have hsn : s.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, (hs i).mpr hi⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image s (fun i => stepSize (x i) (d i)) hsn
  let t := stepSize (x k) (d k)
  have hdk : d k ≠ 0 := (hs k).mp hk
  have ht : 0 < t := stepSize_pos ((mem_fractional x k).mp (hd k hdk)) hdk
  let y (i : α) := x i + t * d i
  refine ⟨y, fun i => step_le_bound (hx i) ht.le (fun hi => hmin i ((hs i).mpr hi)), ?_, ?_⟩
  · intro r
    have heq : (∑ i, y i * v r i) = (∑ i, x i * v r i) + t * ∑ i, d i * v r i := by
      simp only [y, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    rw [heq]
    exact add_nonneg (hf r) (mul_nonneg ht.le (hpos r))
  · apply card_lt_card
    apply Finset.ssubset_of_subset_of_ssubset (s₂ := (fractional x).erase k)
    · intro i hi
      have hyes := (mem_fractional y i).mp hi
      refine mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        rcases hits_boundary (x := x i) hdk with h | h
        · exact hyes.1.ne h.symm
        · exact hyes.2.ne h
      · by_cases hin : d i = 0
        · exact (mem_fractional x i).mpr (by simpa [y, hin] using hyes)
        · exact hd i hin
    · exact erase_ssubset (hd k hdk)

theorem exists_sparse {α : Type*} [Fintype α] (v : Fin 3 → α → ℝ) :
    ∃ x : α → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ r, 0 ≤ ∑ i, x i * v r i) ∧ (fractional x).card ≤ 2 := by
  have h : ∀ (k : ℕ) (x : α → ℝ), (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ r, 0 ≤ ∑ i, x i * v r i) → (fractional x).card = k →
      ∃ y : α → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ r, 0 ≤ ∑ i, y i * v r i) ∧ (fractional y).card ≤ 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hf hk
      by_cases hc : k ≤ 2
      · exact ⟨x, hx, hf, hk ▸ hc⟩
      · obtain ⟨y, hy, hfeas, hsmall⟩ := sparse_step v x hx hf (by omega)
        exact ih _ (by omega) y hy hfeas rfl
  exact h _ (fun _ => 0) (by intro; norm_num [Set.mem_Icc]) (by intro; simp) rfl

end MO308839

namespace MO308839

open Finset

private theorem sign_of_not_fractional {α : Type*} [Fintype α] {x : α → ℝ} {i : α}
    (hx : x i ∈ Set.Icc (-1 : ℝ) 1) (hi : i ∉ fractional x) : UnitSign (x i) := by
  rw [mem_fractional, Set.mem_Ioo] at hi
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (le_antisymm hx.2 (le_of_not_gt fun he => hi ⟨h, he⟩))

private theorem choose_signs_of_two_le_card {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) (v : Fin 3 → α → ℝ)
    (hv : ∀ r i, v r i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ z : α → ℝ, (∀ i, UnitSign (z i)) ∧ ∀ r, -1 ≤ ∑ i, z i * v r i := by
  classical
  obtain ⟨x, hx, hf, hsparse⟩ := exists_sparse v
  obtain ⟨two, hcont, htwo⟩ := (fractional x).exists_superset_card_eq hsparse hcard
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp htwo
  let rest : Finset α := univ \ {i,j}
  have hsplit (f : α → ℝ) : (∑ k, f k) = (∑ k ∈ rest, f k) + f i + f j := by
    have hdisj : {i,j} ⊆ (univ : Finset α) := subset_univ _
    have hs := sum_sdiff hdisj (f := f)
    have hpair : (∑ k ∈ ({i,j} : Finset α), f k) = f i + f j := by simp [hij]
    change (∑ k ∈ rest, f k) + _ = _ at hs
    rw [hpair] at hs
    linarith
  let t (r : Fin 3) := ∑ k ∈ rest, x k * v r k
  obtain ⟨e, u, w, he, hu, hw, hround⟩ := round_two t (fun r => v r i) (fun r => v r j)
    (x i) (x j) (hx i) (hx j) (fun r => hv r i) (fun r => hv r j) (by
      intro r
      simpa only [t, hsplit (fun k => x k * v r k)] using hf r)
  let z (k : α) := if k = i then u else if k = j then w else e * x k
  have hzi : z i = u := by simp [z]
  have hzj : z j = w := by simp [z, hij.symm]
  have hrest {k : α} (hk : k ∈ rest) : k ≠ i ∧ k ≠ j := by
    simpa [rest] using hk
  have hzrest {k : α} (hk : k ∈ rest) : z k = e * x k := by
    simp [z, (hrest hk).1, (hrest hk).2]
  refine ⟨z, fun k => ?_, fun r => ?_⟩
  · by_cases hki : k = i
    · simpa [hki, hzi] using hu
    by_cases hkj : k = j
    · simpa [hkj, hzj] using hw
    have hk : k ∈ rest := by simp [rest, hki, hkj]
    rw [hzrest hk]
    exact he.mul (sign_of_not_fractional (hx k) fun h => (mem_sdiff.mp hk).2 (hcont h))
  · rw [hsplit, hzi, hzj]
    have heq : (∑ k ∈ rest, z k * v r k) = e * t r := by
      unfold t
      rw [mul_sum]
      exact sum_congr rfl fun _ hk => by rw [hzrest hk, mul_assoc]
    rw [heq]
    exact hround r

theorem choose_signs {α : Type*} [Fintype α] (v : Fin 3 → α → ℝ)
    (hv : ∀ r i, v r i ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ z : α → ℝ, (∀ i, UnitSign (z i)) ∧ ∀ r, -1 ≤ ∑ i, z i * v r i := by
  let V (r : Fin 3) (i : α ⊕ Fin 2) : ℝ := Sum.elim (v r) (fun _ => 0) i
  have hc : 2 ≤ Fintype.card (α ⊕ Fin 2) := by simp
  have hV (r : Fin 3) (i : α ⊕ Fin 2) : V r i ∈ Set.Icc (-1 : ℝ) 1 := by
    cases i with
    | inl i => exact hv r i
    | inr i => norm_num [V, Set.mem_Icc]
  obtain ⟨z, hz, hscore⟩ := choose_signs_of_two_le_card hc V hV
  refine ⟨fun i => z (Sum.inl i), fun i => hz _, fun r => ?_⟩
  simpa [Fintype.sum_sum_type, V] using hscore r

end MO308839

namespace MO308839

open Finset

private theorem paired_difference_bound {m : ℕ} (f : Fin (m * 2) → ℝ)
    (hf : Monotone f) (hb : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin m, (f (finProdFinEquiv (i, 1)) - f (finProdFinEquiv (i, 0)))) ≤ 1 := by
  let F (k : ℕ) : ℝ := if h : k < m * 2 then f ⟨k,h⟩ else 1
  have hF (k : ℕ) : F k ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : k < m * 2
    · simpa [F, h] using hb ⟨k,h⟩
    · simp [F, h, Set.mem_Icc]
  have hmono : Monotone F := by
    intro i j hij
    by_cases hj : j < m * 2
    · have hi := lt_of_le_of_lt hij hj
      simpa [F, hi, hj] using hf (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) hij
    · simpa only [F, dif_neg hj] using (hF i).2
  have htel (k : ℕ) : (∑ i ∈ range k, (F (1 + 2 * i) - F (2 * i))) ≤ F (2 * k) := by
    induction k with
    | zero => simpa using (hF 0).1
    | succ k ih =>
      rw [sum_range_succ]
      linarith [hmono (show 1 + 2 * k ≤ 2 * (k + 1) by omega)]
  have hmatch (j : Fin m) :
      f (finProdFinEquiv (j, 1)) - f (finProdFinEquiv (j, 0)) =
        F (1 + 2 * j.val) - F (2 * j.val) := by
    have h₁ : 1 + 2 * j.val < m * 2 := by omega
    have h₀ : 2 * j.val < m * 2 := by omega
    simp [F, h₁, h₀, finProdFinEquiv]
  simp_rw [hmatch]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (1 + 2 * k) - F (2 * k)) m]
  exact (htel m).trans (hF _).2

private theorem signs_sorted {m : ℕ} (U : Fin 4 → Fin (m * 2) → ℝ) (lo : Fin 4 → ℝ)
    (hlo : lo 0 = 0) (hU : ∀ r i, U r i ∈ Set.Icc (lo r) (lo r + 1))
    (hmono : Monotone (U 0)) :
    ∃ z : Fin (m * 2) → ℝ, (∀ i, UnitSign (z i)) ∧ ∀ r, -1 ≤ ∑ i, z i * U r i := by
  let e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
  let D (r : Fin 4) (i : Fin m) := U r (e (i, 0)) - U r (e (i, 1))
  have hD (r : Fin 4) (i : Fin m) : D r i ∈ Set.Icc (-1 : ℝ) 1 := by
    have h₀ := hU r (e (i, 0))
    have h₁ := hU r (e (i, 1))
    exact ⟨by dsimp [D]; linarith [h₀.1, h₁.2], by dsimp [D]; linarith [h₀.2, h₁.1]⟩
  obtain ⟨s, hs, hscore⟩ := choose_signs (fun (r : Fin 3) i => D r.succ i) (fun r i => hD r.succ i)
  let z (i : Fin (m * 2)) := if (e.symm i).2 = 0 then s (e.symm i).1 else -s (e.symm i).1
  have hz (i : Fin (m * 2)) : UnitSign (z i) := by
    change UnitSign (if (e.symm i).2 = 0 then s (e.symm i).1 else -s (e.symm i).1)
    split_ifs
    · exact hs _
    · rcases hs (e.symm i).1 with h | h <;> simp [UnitSign, h]
  have hsum (r : Fin 4) : (∑ i, z i * U r i) = ∑ j, s j * D r j := by
    calc
      (∑ i, z i * U r i) = ∑ i : Fin m × Fin 2, z (e i) * U r (e i) :=
        (e.sum_comp (fun i => z i * U r i)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro j _
        rw [Fin.sum_univ_two]
        simp [z, D]
        ring
  refine ⟨z, hz, fun r => ?_⟩
  rw [hsum]
  refine Fin.cases ?_ (fun r => hscore r) r
  have hfit (i : Fin (m * 2)) : U 0 i ∈ Set.Icc (0 : ℝ) 1 := by simpa [hlo] using hU 0 i
  have hbound := paired_difference_bound (U 0) hmono hfit
  have hterm (i : Fin m) : D 0 i ≤ s i * D 0 i := by
    have hle : U 0 (e (i, 0)) ≤ U 0 (e (i, 1)) := hmono (by simp [e, finProdFinEquiv, Fin.le_def])
    have hn : D 0 i ≤ 0 := sub_nonpos.mpr hle
    rcases hs i with h | h
    · rw [h, neg_one_mul]
      linarith
    · simp [h]
  have hsum' : (∑ i, D 0 i) ≤ ∑ i, s i * D 0 i := sum_le_sum fun i _ => hterm i
  have hsum'' : (∑ i, D 0 i) =
      -(∑ i : Fin m, (U 0 (finProdFinEquiv (i, 1)) - U 0 (finProdFinEquiv (i, 0)))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [D, e]
    ring
  linarith

theorem signs_four {n : ℕ} (U : Fin 4 → Fin n → ℝ) (lo : Fin 4 → ℝ)
    (hlo : lo 0 = 0) (hzero : ∀ r, (0 : ℝ) ∈ Set.Icc (lo r) (lo r + 1))
    (hU : ∀ r i, U r i ∈ Set.Icc (lo r) (lo r + 1)) :
    ∃ z : Fin n → ℝ, (∀ i, UnitSign (z i)) ∧ ∀ r, -1 ≤ ∑ i, z i * U r i := by
  let m := (n + 1) / 2
  have hnm : n ≤ m * 2 := by dsimp [m]; omega
  have heq : n + (m * 2 - n) = m * 2 := Nat.add_sub_of_le hnm
  let e : Fin n ⊕ Fin (m * 2 - n) ≃ Fin (m * 2) := finSumFinEquiv.trans (Fin.castOrderIso heq).toEquiv
  let P (r : Fin 4) (i : Fin (m * 2)) : ℝ := Sum.elim (U r) (fun _ => 0) (e.symm i)
  let p := Tuple.sort (P 0)
  have hp (r : Fin 4) (i : Fin (m * 2)) : P r (p i) ∈ Set.Icc (lo r) (lo r + 1) := by
    unfold P
    cases e.symm (p i) with
    | inl j => exact hU r j
    | inr j => exact hzero r
  obtain ⟨s, hs, hscore⟩ := signs_sorted (fun r i => P r (p i)) lo hlo hp (Tuple.monotone_sort (P 0))
  let z (i : Fin n) : ℝ := s (p.symm (e (Sum.inl i)))
  refine ⟨z, fun i => hs _, fun r => ?_⟩
  have htotal : (∑ i, s i * P r (p i)) = ∑ i, z i * U r i := by
    calc
      (∑ i, s i * P r (p i)) = ∑ i : Fin (m * 2), s (p.symm i) * P r i := by
        simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp p (fun i => s (p.symm i) * P r i)
      _ = ∑ i : Fin n ⊕ Fin (m * 2 - n), s (p.symm (e i)) * P r (e i) :=
        (e.sum_comp (fun i => s (p.symm i) * P r i)).symm
      _ = _ := by simp [Fintype.sum_sum_type, P, z]
  rw [← htotal]
  exact hscore r

end MO308839

namespace MO308839

open Finset

theorem partition {n : ℕ} (a b c d : Fin n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (hb : ∀ i, 0 < b i ∧ b i ≤ 1)
    (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (hd : ∀ i, 0 < d i ∧ d i ≤ 1) :
    ∃ X : Finset (Fin n),
      ∑ i ∈ Xᶜ, a i ≤ 1 + ∑ i ∈ X, a i ∧ ∑ i ∈ Xᶜ, b i ≤ 1 + ∑ i ∈ X, b i ∧
      ∑ i ∈ X, c i ≤ 1 + ∑ i ∈ Xᶜ, c i ∧ ∑ i ∈ X, d i ≤ 1 + ∑ i ∈ Xᶜ, d i := by
  classical
  let U : Fin 4 → Fin n → ℝ := ![a,b,fun i => -c i,fun i => -d i]
  let lo : Fin 4 → ℝ := ![0,0,-1,-1]
  have hzero (r : Fin 4) : (0 : ℝ) ∈ Set.Icc (lo r) (lo r + 1) := by
    fin_cases r <;> norm_num [lo, Set.mem_Icc]
  have hU (r : Fin 4) (i : Fin n) : U r i ∈ Set.Icc (lo r) (lo r + 1) := by
    fin_cases r <;> norm_num [U, lo, Set.mem_Icc]
    · exact ⟨(ha i).1.le, (ha i).2⟩
    · exact ⟨(hb i).1.le, (hb i).2⟩
    · constructor <;> linarith [(hc i).1, (hc i).2]
    · constructor <;> linarith [(hd i).1, (hd i).2]
  obtain ⟨z, hz, hscore⟩ := signs_four U lo (by rfl) hzero hU
  let X : Finset (Fin n) := univ.filter fun i => z i = 1
  have hX (i : Fin n) : i ∈ X ↔ z i = 1 := by simp [X]
  have hsign (i : Fin n) (hi : i ∈ Xᶜ) : z i = -1 := by
    rcases hz i with he | he
    · exact he
    · exact False.elim (mem_compl.mp hi ((hX i).mpr he))
  have hsplit (f : Fin n → ℝ) :
      (∑ i, z i * f i) = (∑ i ∈ X, f i) - ∑ i ∈ Xᶜ, f i := by
    have hpos : (∑ i ∈ X, z i * f i) = ∑ i ∈ X, f i :=
      sum_congr rfl fun i hi => by rw [(hX i).mp hi, one_mul]
    have hneg : (∑ i ∈ Xᶜ, z i * f i) = -(∑ i ∈ Xᶜ, f i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [hsign i hi, neg_one_mul]
    rw [← sum_add_sum_compl X, hpos, hneg, sub_eq_add_neg]
  have h₀ : -1 ≤ ∑ i, z i * a i := hscore 0
  have h₁ : -1 ≤ ∑ i, z i * b i := hscore 1
  have h₂ : -1 ≤ ∑ i, z i * -c i := hscore 2
  have h₃ : -1 ≤ ∑ i, z i * -d i := hscore 3
  rw [hsplit] at h₀ h₁
  simp only [mul_neg, sum_neg_distrib, hsplit] at h₂ h₃
  exact ⟨X, by linarith, by linarith, by linarith, by linarith⟩

end MO308839

theorem OMA.solution : type_of% @OMA.S_mo_308839.main := by
  intro n a b c d ha hb hc hd
  exact MO308839.partition a b c d ha hb hc hd
