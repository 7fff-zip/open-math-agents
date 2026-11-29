import OMAStatements.S_mse_4445539

/-!
# A fixed ball in the sum of an open set and a curve of unit length

Formalization of Terry Tao's 2023 multiscale argument on MathOverflow.
https://mathoverflow.net/a/445176

A compact inner approximation supplies occupied cells in a fine grid. At each
coarser scale a finite averaging argument chooses shifts that cover whole cells
with a controlled loss of density. Torus shifts lift to at most four planar
shifts each. A closed walk visits the shifts, and its length stays within the
budget at every scale. Smoothly parametrizing the walk and adding one segment
gives a globally smooth curve of length exactly one.
-/

open Set MeasureTheory Finset
open scoped BigOperators

namespace OMA.Mse4445539

open OMA.S_mse_4445539 (R2 unitSquare)

noncomputable def walkPoints : List R2 → Set R2
  | [] => {0}
  | v :: w => insert 0 ((fun x => v + x) '' walkPoints w)

noncomputable def walkLength (w : List R2) : ℝ := (w.map fun v => ‖v‖).sum

lemma walk_zero (w : List R2) : 0 ∈ walkPoints w := by
  cases w <;> simp [walkPoints]

lemma walkLength_nonneg (w : List R2) : 0 ≤ walkLength w := by
  induction w with
  | nil => simp [walkLength]
  | cons v w ih => exact add_nonneg (norm_nonneg _) ih

lemma walkLength_append (u v : List R2) :
    walkLength (u ++ v) = walkLength u + walkLength v := by
  simp [walkLength, List.sum_append]

lemma walk_append_left (u v : List R2) : walkPoints u ⊆ walkPoints (u ++ v) := by
  induction u with
  | nil =>
    simpa [walkPoints] using walk_zero v
  | cons x u ih =>
    simpa [walkPoints] using insert_subset_insert (image_mono (f := fun y => x + y) ih)

lemma walk_append_right (u v : List R2) {x : R2} (hx : x ∈ walkPoints v) :
    u.sum + x ∈ walkPoints (u ++ v) := by
  induction u with
  | nil => simpa using hx
  | cons a u ih =>
    exact mem_insert_of_mem _ ⟨u.sum + x, ih, by simp [add_assoc]⟩

lemma smooth_walk (w : List R2) (a b : ℝ) (hab : a < b) :
    ∃ γ : ℝ → R2, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∀ t ≤ a, γ t = 0) ∧ (∀ t ≥ b, γ t = w.sum) ∧
      walkPoints w ⊆ γ '' Icc a b ∧
      (∫ t in a..b, ‖deriv γ t‖) = walkLength w := by
  induction w generalizing a b with
  | nil =>
    refine ⟨fun _ => 0, contDiff_const, by simp, by simp, ?_, by simp [walkLength]⟩
    intro x hx
    rcases (show x = 0 from hx) with rfl
    exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  | cons v w ih =>
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    obtain ⟨η, hη, hη₀, hη₁, hηimage, hηlength⟩ := ih m b hmb
    let θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (m - a))
    have hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (m - a))
    have hθ₀ (t : ℝ) (ht : t ≤ a) : θ t = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
        (sub_nonneg.mpr ham.le))
    have hθ₁ (t : ℝ) (ht : m ≤ t) : θ t = 1 :=
      Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (sub_pos.mpr ham), one_mul]; linarith)
    have hθmono : Monotone θ :=
      Real.smoothTransition.monotone.comp (fun _ _ h =>
        div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr ham.le))
    let γ : ℝ → R2 := fun t => θ t • v + η t
    have hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ := (hθ.smul contDiff_const).add hη
    have hγ₀ (t : ℝ) (ht : t ≤ a) : γ t = 0 := by
      simp [γ, hθ₀ t ht, hη₀ t (ht.trans ham.le)]
    have hγ₁ (t : ℝ) (ht : b ≤ t) : γ t = (v :: w).sum := by
      simp [γ, hθ₁ t (hmb.le.trans ht), hη₁ t ht]
    refine ⟨γ, hγ, hγ₀, hγ₁, ?_, ?_⟩
    · intro x hx
      change x ∈ insert 0 ((fun y => v + y) '' walkPoints w) at hx
      rcases mem_insert_iff.mp hx with rfl | ⟨y, hy, rfl⟩
      · exact ⟨a, ⟨le_rfl, hab.le⟩, hγ₀ a le_rfl⟩
      · obtain ⟨t, ht, rfl⟩ := hηimage hy
        exact ⟨t, ⟨ham.le.trans ht.1, ht.2⟩, by simp [γ, hθ₁ t ht.1]⟩
    · have hcont : Continuous (fun t => ‖deriv γ t‖) :=
        (hγ.continuous_deriv (by simp)).norm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m b)]
      have hfirst : (∫ t in a..m, ‖deriv γ t‖) = ‖v‖ := by
        have heq : EqOn γ (fun t => θ t • v) (Ioo a m) := by
          intro t ht
          simp [γ, hη₀ t (mem_Ioo.mp ht).2.le]
        calc
          _ = ∫ t in a..m, deriv θ t * ‖v‖ := by
            apply intervalIntegral.integral_congr_Ioo_of_le ham.le
            intro t ht
            change ‖deriv γ t‖ = deriv θ t * ‖v‖
            rw [heq.deriv isOpen_Ioo ht, ((hθ.differentiable (by simp) t).hasDerivAt.smul_const v).deriv,
              norm_smul, Real.norm_of_nonneg (hθmono.deriv_nonneg)]
          _ = _ := by
            rw [intervalIntegral.integral_mul_const,
              intervalIntegral.integral_deriv_eq_sub
                (fun t _ => hθ.differentiable (by simp) t)
                ((hθ.continuous_deriv (by simp)).intervalIntegrable a m),
              hθ₁ m le_rfl, hθ₀ a le_rfl]
            simp
      have hlast : (∫ t in m..b, ‖deriv γ t‖) = walkLength w := by
        rw [← hηlength]
        have heq : EqOn γ (fun t => v + η t) (Ioo m b) := by
          intro t ht
          simp [γ, hθ₁ t (mem_Ioo.mp ht).1.le]
        apply intervalIntegral.integral_congr_Ioo_of_le hmb.le
        intro t ht
        change ‖deriv γ t‖ = ‖deriv η t‖
        rw [heq.deriv isOpen_Ioo ht, ((hη.differentiable (by simp) t).hasDerivAt.const_add v).deriv]
      rw [hfirst, hlast]
      rfl

lemma smooth_unit_walk (w : List R2) (hw : walkLength w ≤ 1) :
    ∃ γ : ℝ → R2, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧ walkPoints w ⊆ γ '' Icc (0 : ℝ) 1 ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) = 1 := by
  let pad : R2 := PiLp.single 2 0 (1 - walkLength w)
  obtain ⟨γ, hγ, -, -, himage, hlength⟩ :=
    smooth_walk (w ++ [pad]) 0 1 zero_lt_one
  refine ⟨γ, hγ, (walk_append_left w [pad]).trans himage, ?_⟩
  rw [hlength, walkLength_append]
  change walkLength w + (‖pad‖ + 0) = 1
  rw [add_zero, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw)]
  ring

-- Visiting a translated copy of a closed walk and returning to the origin
-- costs only the length of the walk and the two trips to its starting point.
lemma loop_over_shifts (w shifts : List R2) (hw : w.sum = 0) (r : ℝ)
    (hr : ∀ v ∈ shifts, ‖v‖ ≤ r) :
    ∃ u : List R2, u.sum = 0 ∧
      walkLength u ≤ (shifts.length : ℝ) * (2 * r + walkLength w) ∧
      ∀ v ∈ shifts, ∀ z ∈ walkPoints w, v + z ∈ walkPoints u := by
  induction shifts with
  | nil => exact ⟨[], rfl, by simp [walkLength], by simp⟩
  | cons v shifts ih =>
    have hv := hr v (List.mem_cons_self)
    obtain ⟨u, hu, hlen, himage⟩ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    let s := v :: (w ++ [-v])
    have hs : s.sum = 0 := by simp [s, List.sum_append, hw]
    refine ⟨s ++ u, by simp [List.sum_append, hs, hu], ?_, ?_⟩
    · rw [walkLength_append]
      have he : walkLength s = ‖v‖ + walkLength w + ‖v‖ := by
        change ‖v‖ + walkLength (w ++ [-v]) = _
        rw [walkLength_append]
        simp [walkLength, add_assoc]
      rw [he]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul]
      linarith only [hv, hlen]
    · intro x hx z hz
      rcases List.mem_cons.mp hx with h | hx
      · subst x
        apply walk_append_left s u
        change v + z ∈ insert 0 ((fun y => v + y) '' walkPoints (w ++ [-v]))
        exact mem_insert_of_mem _ ⟨z, walk_append_left w [-v] hz, rfl⟩
      · simpa only [hs, zero_add] using walk_append_right s u (himage x hx z hz)

-- Average the number of still-uncovered points over all torus shifts.
lemma sum_miss_count {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (x : G)
    (B : Finset G) :
    (∑ g : G, if x - g ∈ B then (0 : ℝ) else 1) = Fintype.card G - (B.card : ℝ) := by
  classical
  let e : G ≃ G :=
    { toFun := fun g => x - g
      invFun := fun g => x - g
      left_inv := fun g => sub_sub_cancel x g
      right_inv := fun g => sub_sub_cancel x g }
  calc
    _ = ∑ g : G, if g ∈ B then (0 : ℝ) else 1 :=
      e.sum_comp (fun g => if g ∈ B then (0 : ℝ) else 1)
    _ = _ := by
      rw [sum_ite]
      simp only [sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
      have h : univ.filter (fun g => g ∉ B) = (Finset.univ : Finset G) \ B := by ext; simp
      rw [h, card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ B)]

lemma greedy_shifts {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (B : I → Finset G) (good : Finset I) (p : ℝ) (hp : p ≤ 1)
    (hg : ∀ i ∈ good, p * Fintype.card G ≤ (B i).card) (j : ℕ) :
    ∃ shifts : List G, shifts.length = j ∧
      (((good.product univ).filter
        (fun x : I × G => ∀ g ∈ shifts, x.2 - g ∉ B x.1)).card : ℝ) ≤
        (1 - p) ^ j * (Fintype.card G : ℝ) * Fintype.card I := by
  classical
  let M (shifts : List G) := (good.product (univ : Finset G)).filter
    (fun x : I × G => ∀ g ∈ shifts, x.2 - g ∉ B x.1)
  have hM (shifts : List G) : M shifts ⊆ good.product univ := filter_subset _ _
  change ∃ shifts, shifts.length = j ∧ ((M shifts).card : ℝ) ≤ _
  induction j with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [pow_zero, one_mul]
    calc
      _ ≤ (good.card : ℝ) * Fintype.card G := by
        exact_mod_cast (Finset.card_le_card (hM [])).trans_eq (by simp)
      _ ≤ _ := by
        rw [mul_comm (Fintype.card G : ℝ)]
        gcongr
        exact_mod_cast card_le_univ good
  | succ j ih =>
    obtain ⟨L, hL, hLcard⟩ := ih
    have hf (g : G) : M (g :: L) = (M L).filter (fun x => x.2 - g ∉ B x.1) := by
      ext x
      simp [M, and_left_comm, and_comm]
    have hsum (g : G) : ((M (g :: L)).card : ℝ) =
        ∑ x ∈ M L, if x.2 - g ∈ B x.1 then 0 else 1 := by
      rw [hf, sum_ite]
      simp
    have haveg : ∃ g : G, ((M (g :: L)).card : ℝ) ≤ ((M L).card : ℝ) * (1 - p) := by
      suffices hs : (∑ g : G, ((M (g :: L)).card : ℝ)) ≤
          ∑ _ : G, ((M L).card : ℝ) * (1 - p) by
        obtain ⟨g, -, h⟩ := exists_le_of_sum_le (s := (univ : Finset G)) univ_nonempty hs
        exact ⟨g, h⟩
      simp_rw [hsum]
      rw [sum_comm]
      simp_rw [sum_miss_count]
      rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, mul_comm (Fintype.card G : ℝ),
        mul_assoc]
      calc
        _ ≤ ∑ _ ∈ M L, (Fintype.card G : ℝ) * (1 - p) := by
          apply sum_le_sum
          intro x hx
          have hx' := (mem_product.mp (hM L hx)).1
          linarith [hg _ hx']
        _ = _ := by simp
    obtain ⟨g, hg'⟩ := haveg
    refine ⟨g :: L, by simp [hL], hg'.trans ?_⟩
    calc
      _ ≤ ((1 - p) ^ j * (Fintype.card G : ℝ) * Fintype.card I) * (1 - p) :=
        mul_le_mul_of_nonneg_right hLcard (sub_nonneg.mpr hp)
      _ = _ := by rw [pow_succ]; ring

lemma cover_blocks {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    (B : I → Finset G) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (j : ℕ)
    (hj : (1 - p) ^ j * (Fintype.card G : ℝ) ≤ p) :
    ∃ L : List G, L.length = j ∧ ∃ C : Finset I,
      (∑ i : I, (B i).card / (Fintype.card G : ℝ)) ≤ (C.card : ℝ) + (2 * p) * Fintype.card I ∧
      ∀ i ∈ C, ∀ x : G, ∃ g ∈ L, x - g ∈ B i := by
  classical
  let good := univ.filter (fun i => p * Fintype.card G ≤ ((B i).card : ℝ))
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨L, hL, hM⟩ :=
    greedy_shifts B good p hp₁ (fun i hi => (mem_filter.mp hi).2) j
  let full := good.filter (fun i => ∀ x : G, ∃ g ∈ L, x - g ∈ B i)
  refine ⟨L, hL, full, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have hgood :
      (∑ i : I, (B i).card / (Fintype.card G : ℝ)) ≤ (good.card : ℝ) + p * Fintype.card I := by
    calc
      _ ≤ ∑ i : I, ((if i ∈ good then (1 : ℝ) else 0) + p) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ good
        · have hi₁ : (B i).card ≤ Fintype.card G := card_le_univ _
          have hd : (B i).card / (Fintype.card G : ℝ) ≤ 1 := by
            rw [div_le_iff₀ hG, one_mul]
            exact_mod_cast hi₁
          simp [hi]
          linarith
        · have hd : ¬ p * Fintype.card G ≤ ((B i).card : ℝ) := by simpa [good] using hi
          simp only [hi, if_false, zero_add]
          exact (div_le_iff₀ hG).mpr (le_of_lt (lt_of_not_ge hd))
      _ = _ := by
        simp [sum_add_distrib, nsmul_eq_mul, mul_comm p]
  have hbad : ((good \ full).card : ℝ) ≤ p * Fintype.card I := by
    let H := (good.product (univ : Finset G)).filter
      (fun x => ∀ g ∈ L, x.2 - g ∉ B x.1)
    have hx (i : I) (hi : i ∈ good \ full) : ∃ x : G, ∀ g ∈ L, x - g ∉ B i := by
      have h := (mem_sdiff.mp hi).2
      simp only [full, mem_filter, (mem_sdiff.mp hi).1, true_and] at h
      push Not at h
      exact h
    let f (i : I) : G := if hi : i ∈ good \ full then (hx i hi).choose else 0
    have hcard : (good \ full).card ≤ H.card := by
      refine card_le_card_of_injOn (fun i => (i, f i)) ?_ ?_
      · intro i hi
        change i ∈ good \ full at hi
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hi).1, mem_univ _⟩,
          by simpa only [f, dif_pos hi] using (hx i hi).choose_spec⟩
      · intro i _ k _ e
        exact congrArg Prod.fst e
    exact (by exact_mod_cast hcard : ((good \ full).card : ℝ) ≤ H.card) |>.trans <|
      hM.trans (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
  have hsplit :
      ((good \ full).card : ℝ) + (full.card : ℝ) = good.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
  linarith

-- Each coarse grid cell is a product of cyclic grids at the finer scale.
abbrev Grid (q : ℕ) := Fin 2 → Fin q

noncomputable def lower (q : ℕ) (i : Grid q) (d : Fin 2) : ℝ := (i d).val / (q : ℝ)

noncomputable def upper (q : ℕ) (i : Grid q) (d : Fin 2) : ℝ := ((i d).val + 1) / (q : ℝ)

noncomputable def cell (q : ℕ) (i : Grid q) : Set R2 :=
  WithLp.ofLp ⁻¹' Icc (lower q i) (upper q i)

lemma card_grid (q : ℕ) : Fintype.card (Grid q) = q ^ 2 := by
  simp [Grid]

lemma volume_cell (q : ℕ) (i : Grid q) :
    volume (cell q i) = ENNReal.ofReal (1 / (q : ℝ)) ^ 2 := by
  rw [cell, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp only [upper, lower, add_div, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma norm_le_two {x : R2} {r : ℝ} (hr : 0 ≤ r) (h : ∀ d, |x d| ≤ r) :
    ‖x‖ ≤ 2 * r := by
  have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) x
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  have h₀ := sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using h 0 : |x 0| ≤ |r|)
  have h₁ := sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using h 1 : |x 1| ≤ |r|)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg r]

lemma cell_dist_le {q : ℕ} (hq : 0 < q) (i : Grid q) {x y : R2}
    (hx : x ∈ cell q i) (hy : y ∈ cell q i) : dist x y ≤ 2 / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [dist_eq_norm, show (2 : ℝ) / q = 2 * (1 / q) by ring]
  apply norm_le_two (by positivity)
  intro d
  have hx₀ : lower q i d ≤ x d := hx.1 d
  have hx₁ : x d ≤ upper q i d := hx.2 d
  have hy₀ : lower q i d ≤ y d := hy.1 d
  have hy₁ : y d ≤ upper q i d := hy.2 d
  simp only [lower, upper, add_div] at hx₀ hx₁ hy₀ hy₁
  change |x d - y d| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma grid_coordinate {q : ℕ} (hq : 0 < q) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∃ i : Fin q, (i.val : ℝ) / q ≤ x ∧ x ≤ (i.val + 1 : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases h : x < 1
  · let y := x * (q : ℝ)
    have hy : 0 ≤ y := mul_nonneg hx₀ hqr.le
    have hlt : y < q := by dsimp [y]; nlinarith
    have hi : ⌊y⌋₊ < q := (Nat.floor_lt hy).2 hlt
    refine ⟨⟨⌊y⌋₊, hi⟩, (div_le_iff₀ hqr).mpr (Nat.floor_le hy),
      (le_div_iff₀ hqr).mpr (Nat.lt_floor_add_one y).le⟩
  · have h' : x = 1 := le_antisymm hx₁ (le_of_not_gt h)
    have hp : q - 1 < q := by omega
    have hsum : ((q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast (by omega : q - 1 + 1 = q)
    refine ⟨⟨q - 1, hp⟩, ?_, ?_⟩
    · rw [h', div_le_iff₀ hqr, one_mul]
      exact_mod_cast Nat.sub_le q 1
    · rw [h', le_div_iff₀ hqr, one_mul]
      exact hsum.ge

lemma grid_covers {q : ℕ} (hq : 0 < q) {x : R2} (hx : x ∈ unitSquare) :
    ∃ i : Grid q, x ∈ cell q i := by
  have h (d : Fin 2) : ∃ i : Fin q, (i.val : ℝ) / q ≤ x d ∧ x d ≤ (i.val + 1 : ℝ) / q := by
    have hx' : x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := hx
    fin_cases d
    · exact grid_coordinate hq hx'.1.1 hx'.1.2
    · exact grid_coordinate hq hx'.2.1 hx'.2.2
  choose i hi using h
  exact ⟨i, ⟨fun d => (hi d).1, fun d => (hi d).2⟩⟩

lemma ball_in_cell {q : ℕ} (hq : 0 < q) (i : Grid q) :
    ∃ x : R2, Metric.ball x (1 / (2 * (q : ℝ))) ⊆ cell q i := by
  let x : R2 := WithLp.toLp 2 (fun d => ((i d).val + 1 / 2 : ℝ) / q)
  refine ⟨x, ?_⟩
  intro y hy
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h (d : Fin 2) : lower q i d ≤ y d ∧ y d ≤ upper q i d := by
    have hdist : ‖y - x‖ < 1 / (2 * (q : ℝ)) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hb := (PiLp.norm_apply_le (y - x) d).trans_lt hdist
    rw [Real.norm_eq_abs] at hb
    change |y d - ((i d).val + 1 / 2 : ℝ) / q| < 1 / (2 * (q : ℝ)) at hb
    have h₁ := abs_lt.mp hb
    have heq : (1 : ℝ) / (2 * q) = (1 / 2) / q := by ring
    rw [heq, add_div] at h₁
    simp only [lower, upper, add_div]
    constructor <;> linarith only [h₁.1, h₁.2, show (1 : ℝ) / q = 2 * ((1 / 2) / q) by ring]
  exact ⟨fun d => (h d).1, fun d => (h d).2⟩

def refineGrid (q m : ℕ) : Grid q × Grid m ≃ Grid (q * m) where
  toFun p d := finProdFinEquiv (p.1 d, p.2 d)
  invFun p := (fun d => (finProdFinEquiv.symm (p d)).1,
    fun d => (finProdFinEquiv.symm (p d)).2)
  left_inv p := by ext d <;> simp
  right_inv p := by
    funext d
    exact finProdFinEquiv.apply_symm_apply (p d)

lemma refineGrid_val (q m : ℕ) (i : Grid q) (k : Grid m) (d : Fin 2) :
    ((refineGrid q m (i, k)) d).val = (k d).val + m * (i d).val := rfl

lemma cell_refines {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {x : R2} (i : Grid q)
    (hx : x ∈ cell q i) : ∃ k : Grid m, x ∈ cell (q * m) (refineGrid q m (i, k)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hl (d : Fin 2) : (i d).val ≤ (q : ℝ) * x d := by
    have hi := (div_le_iff₀ hqr).mp (hx.1 d)
    linarith
  have hu (d : Fin 2) : (q : ℝ) * x d ≤ (i d).val + 1 := by
    have hi := (le_div_iff₀ hqr).mp (hx.2 d)
    linarith
  have h (d : Fin 2) := grid_coordinate hm
    (show 0 ≤ (q : ℝ) * x d - (i d).val by linarith [hl d])
    (show (q : ℝ) * x d - (i d).val ≤ 1 by linarith [hu d])
  choose k hk using h
  have hh (d : Fin 2) :
      lower (q*m) (refineGrid q m (i,k)) d ≤ x d ∧
        x d ≤ upper (q*m) (refineGrid q m (i,k)) d := by
    constructor
    · have h := (div_le_iff₀ hmr).mp (hk d).1
      simp only [lower, refineGrid_val, Nat.cast_add, Nat.cast_mul]
      rw [div_le_iff₀ (mul_pos hqr hmr)]
      nlinarith only [h]
    · have h := (le_div_iff₀ hmr).mp (hk d).2
      simp only [upper, refineGrid_val, Nat.cast_add, Nat.cast_mul]
      rw [le_div_iff₀ (mul_pos hqr hmr)]
      nlinarith only [h]
  exact ⟨k, ⟨fun d => (hh d).1, fun d => (hh d).2⟩⟩

noncomputable def physicalShift (q m : ℕ) (s : Grid m) (carry : Fin 2 → Bool) : R2 :=
  WithLp.toLp 2 (fun d => ((s d).val - (if carry d then (m : ℝ) else 0)) / ((q * m : ℕ) : ℝ))

lemma norm_physicalShift {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (s : Grid m)
    (carry : Fin 2 → Bool) : ‖physicalShift q m s carry‖ ≤ 2 / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hprod : (0 : ℝ) < ((q * m : ℕ) : ℝ) := by push_cast; positivity
  rw [show (2 : ℝ) / q = 2 * (1 / q) by ring]
  apply norm_le_two (by positivity)
  intro d
  change |((s d).val - (if carry d then (m : ℝ) else 0)) / ((q * m : ℕ) : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hprod, div_le_iff₀ hprod, Nat.cast_mul]
  have hu : (s d).val < m := (s d).isLt
  have hur : ((s d).val : ℝ) < m := by exact_mod_cast hu
  have hlr : (0 : ℝ) ≤ (s d).val := by positivity
  rw [show (1 : ℝ) / q * (q * m) = m by field_simp]
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma cell_shift {q m : ℕ} [NeZero m] (i : Grid q) (k s : Grid m) {x : R2}
    (hx : x ∈ cell (q * m) (refineGrid q m (i,k))) :
    ∃ carry : Fin 2 → Bool, x - physicalShift q m s carry ∈
      cell (q * m) (refineGrid q m (i,k-s)) := by
  let carry (d : Fin 2) : Bool := decide (m ≤ ((k-s) d).val + (s d).val)
  refine ⟨carry, ?_⟩
  have hcoords (d : Fin 2) : ((k d).val : ℝ) =
      ((k-s) d).val + ((s d).val : ℝ) - (if carry d then (m : ℝ) else 0) := by
    have h := congrArg (fun f : Grid m => (f d).val) (sub_add_cancel k s)
    change (((k-s) d) + s d).val = (k d).val at h
    rw [Fin.val_add] at h
    have h₁ := ((k-s) d).isLt
    have h₂ := (s d).isLt
    by_cases hle : m ≤ ((k-s) d).val + (s d).val
    · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at h
      have heq : (k d).val + m = ((k-s) d).val + (s d).val := by omega
      have her : ((k d).val : ℝ) + m = ((k-s) d).val + ((s d).val : ℝ) := by exact_mod_cast heq
      simp only [carry, decide_eq_true_eq, if_pos hle]
      linarith only [her]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      simp only [carry, decide_eq_true_eq, if_neg hle, sub_zero]
      exact_mod_cast h.symm
  have heq (d : Fin 2) (c : ℝ) :
      (((refineGrid q m (i,k-s) d).val : ℝ) + c) / ((q*m : ℕ) : ℝ) +
        physicalShift q m s carry d =
      (((refineGrid q m (i,k) d).val : ℝ) + c) / ((q*m : ℕ) : ℝ) := by
    change _ + (((s d).val : ℝ) - _) / _ = _
    simp only [refineGrid_val, Nat.cast_add, Nat.cast_mul, ← add_div]
    rw [hcoords d]
    ring
  constructor
  · intro d
    have h := hx.1 d
    change lower (q*m) (refineGrid q m (i,k-s)) d ≤ x d - physicalShift q m s carry d
    have he := heq d 0
    simp only [add_zero] at he
    rw [le_sub_iff_add_le]
    exact he ▸ h
  · intro d
    have h := hx.2 d
    change x d - physicalShift q m s carry d ≤ upper (q*m) (refineGrid q m (i,k-s)) d
    rw [sub_le_iff_le_add]
    change x d ≤ ((↑((refineGrid q m (i,k-s) d).val) + 1 : ℝ) / ((q*m : ℕ) : ℝ)) + _
    rw [heq d 1]
    exact h

-- The refinement ratios outrun the number of shifts, while the permitted
-- density losses form a geometric sequence.
def ratio (n : ℕ) : ℕ := 2 ^ (2*n + 32)

def denominator : ℕ → ℕ
  | 0 => 2 ^ 24
  | n + 1 => denominator n * ratio n

def shiftCount (n : ℕ) : ℕ := 2 ^ (n + 10) * (5*n + 74)

noncomputable def loss (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (n + 10)

noncomputable def lengthCap (n : ℕ) : ℝ := (2 : ℝ) ^ (2*n + 22) / denominator n

lemma ratio_two_le (n : ℕ) : 2 ≤ ratio n := by
  unfold ratio
  calc
    2 = 2 ^ (1 : ℕ) := by norm_num
    _ ≤ 2 ^ (2*n + 32) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma ratio_pos (n : ℕ) : 0 < ratio n := lt_of_lt_of_le (by norm_num) (ratio_two_le n)

lemma denominator_ge (n : ℕ) : n + 1 ≤ denominator n := by
  induction n with
  | zero => norm_num [denominator]
  | succ n ih =>
    calc
      n + 1 + 1 ≤ (n + 1) * 2 := by omega
      _ ≤ denominator n * ratio n := Nat.mul_le_mul ih (ratio_two_le n)
      _ = denominator (n + 1) := rfl

lemma denominator_pos (n : ℕ) : 0 < denominator n := by
  have := denominator_ge n
  omega

lemma loss_nonneg (n : ℕ) : 0 ≤ loss n := by unfold loss; positivity

lemma loss_le_one (n : ℕ) : loss n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma loss_succ (n : ℕ) : loss (n + 1) = loss n / 2 := by
  unfold loss
  rw [show n + 1 + 10 = n + 10 + 1 by omega, pow_succ]
  ring

lemma loss_le_initial (n : ℕ) : loss n ≤ 1 / 1024 := by
  calc
    loss n ≤ ((2 : ℝ)⁻¹) ^ (10 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

lemma shiftCount_le (n : ℕ) : shiftCount n ≤ 2 ^ (2*n + 17) := by
  have h (k : ℕ) : 5*k + 74 ≤ 2 ^ (k + 7) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]
      omega
  calc
    shiftCount n ≤ 2 ^ (n + 10) * 2 ^ (n + 7) := Nat.mul_le_mul_left _ (h n)
    _ = _ := by rw [← pow_add]; congr 1; omega

lemma enough_shifts (n : ℕ) : (1 - loss n) ^ shiftCount n * (ratio n : ℝ) ^ 2 ≤ loss n := by
  let b := 5*n + 74
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc : (shiftCount n : ℝ) = (2 : ℝ) ^ (n + 10) * b := by
    simp [shiftCount, b]
  have heq : (b : ℝ) / shiftCount n = loss n := by
    rw [hc, loss, inv_pow]
    have hbp : (0 : ℝ) < b := by dsimp [b]; positivity
    field_simp
  have hpow : (1 - loss n) ^ shiftCount n ≤ Real.exp (-(b : ℝ)) := by
    rw [← heq]
    apply Real.one_sub_div_pow_le_exp_neg
    rw [hc]
    simpa using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (2 : ℝ) ^ (n + 10) from one_le_pow₀ (by norm_num)) hb
  have hexp : Real.exp (-1 : ℝ) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
  calc
    _ ≤ Real.exp (-(b : ℝ)) * (ratio n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = Real.exp (-1 : ℝ) ^ b * (ratio n : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ ((2 : ℝ)⁻¹) ^ b * (ratio n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp _) (sq_nonneg _)
    _ = loss n := by
      rw [loss, inv_pow, inv_pow, ratio, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
        show b = (n + 10) + (2*n + 32)*2 by dsimp [b]; omega, pow_add]
      field_simp

lemma lengthCap_nonneg (n : ℕ) : 0 ≤ lengthCap n := by unfold lengthCap; positivity

lemma child_lengthCap (n : ℕ) : lengthCap (n + 1) ≤ 1 / (denominator n : ℝ) := by
  have hq : (0 : ℝ) < denominator n := by exact_mod_cast denominator_pos n
  have hm : (0 : ℝ) < ratio n := by exact_mod_cast ratio_pos n
  calc
    lengthCap (n + 1) ≤ (ratio n : ℝ) / (denominator n * (ratio n : ℝ)) := by
      rw [lengthCap, denominator, Nat.cast_mul]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hq.le hm.le)
      rw [ratio, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by field_simp

lemma shift_lengthCap (n : ℕ) :
    (4 * (shiftCount n : ℝ)) * (5 / (denominator n : ℝ)) ≤ lengthCap n := by
  have hj : (shiftCount n : ℝ) ≤ (2 : ℝ) ^ (2*n + 17) := by exact_mod_cast shiftCount_le n
  rw [lengthCap, show (4 * (shiftCount n : ℝ)) * (5 / (denominator n : ℝ)) =
    (20 * (shiftCount n : ℝ)) / denominator n by ring]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    20 * (shiftCount n : ℝ) ≤ 20 * (2 : ℝ) ^ (2*n + 17) :=
      mul_le_mul_of_nonneg_left hj (by norm_num)
    _ ≤ (2 : ℝ) ^ (2*n + 22) := by
      rw [show 2*n + 22 = (2*n + 17) + 5 by omega, pow_add (2 : ℝ) (2*n+17) 5, mul_comm 20]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

-- Pass from Lebesgue measure to a finite union of closed grid cells.
lemma initial_grid {A : Set R2} (hA : IsOpen A) (hunit : A ⊆ unitSquare)
    (hvol : (1 : ENNReal) / 100 < volume A) :
    ∃ n : ℕ, ∃ B : Finset (Grid (denominator n)),
      (1 : ℝ) / 100 < (B.card : ℝ) / (denominator n : ℝ)^2 ∧
      ∀ i ∈ B, cell (denominator n) i ⊆ A := by
  classical
  obtain ⟨K, hKA, hKcompact, hKvol⟩ := hA.exists_lt_isCompact hvol
  obtain ⟨r, hr, hrK⟩ := hKcompact.exists_thickening_subset_open hA hKA
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have hq : (0 : ℝ) < denominator n := by exact_mod_cast denominator_pos n
  have hqn : (n : ℝ) ≤ (denominator n : ℝ) := by
    exact_mod_cast (Nat.le_succ n).trans (denominator_ge n)
  have hsmall : 2 / (denominator n : ℝ) < r := by
    apply (div_lt_iff₀ hq).mpr
    have h := (div_lt_iff₀ hr).mp (hn.trans_le hqn)
    simpa only [mul_comm] using h
  let B := (Finset.univ : Finset (Grid (denominator n))).filter (fun i => cell (denominator n) i ⊆ A)
  refine ⟨n, B, ?_, fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have hcover : K ⊆ ⋃ i ∈ B, cell (denominator n) i := by
    intro x hx
    obtain ⟨i, hi⟩ := grid_covers (denominator_pos n) (hunit (hKA hx))
    have hsub : cell (denominator n) i ⊆ A := by
      intro y hy
      apply hrK
      exact Metric.mem_thickening_iff.mpr
        ⟨x, hx, (cell_dist_le (denominator_pos n) i hy hi).trans_lt hsmall⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hi⟩⟩
  have hbound : volume K ≤ ENNReal.ofReal ((B.card : ℝ) / (denominator n : ℝ)^2) := by
    calc
      volume K ≤ volume (⋃ i ∈ B, cell (denominator n) i) := measure_mono hcover
      _ ≤ ∑ i ∈ B, volume (cell (denominator n) i) := measure_biUnion_finset_le _ _
      _ = _ := by
        have hconst : ENNReal.ofReal (1 / (denominator n : ℝ)) ^ 2 =
            ENNReal.ofReal (1 / (denominator n : ℝ)^2) := by
          rw [← ENNReal.ofReal_pow (by positivity), div_pow, one_pow]
        simp only [volume_cell, hconst, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  have h100 : ENNReal.ofReal (1 / 100 : ℝ) = (1 : ENNReal) / 100 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp
  rw [h100]
  exact hKvol.trans_le hbound

lemma fiber_sum (q m : ℕ) (B : Finset (Grid (q*m))) :
    (∑ i : Grid q,
      ((Finset.univ.filter fun k : Grid m => refineGrid q m (i,k) ∈ B).card : ℝ)) =
      (B.card : ℝ) := by
  classical
  calc
    _ = ∑ i : Grid q, ∑ k : Grid m, if refineGrid q m (i,k) ∈ B then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ p : Grid q × Grid m, if refineGrid q m p ∈ B then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Grid (q*m), if a ∈ B then (1 : ℝ) else 0 :=
      (refineGrid q m).sum_comp (fun a => if a ∈ B then (1 : ℝ) else 0)
    _ = _ := by simp

noncomputable def physicalShifts (q m : ℕ) (L : List (Grid m)) : List R2 :=
  L.flatMap (fun s => ((Finset.univ : Finset (Fin 2 → Bool)).toList.map (physicalShift q m s)))

lemma length_physicalShifts (q m : ℕ) (L : List (Grid m)) :
    (physicalShifts q m L).length = 4 * L.length := by
  induction L with
  | nil => simp [physicalShifts]
  | cons s L ih =>
    simp only [physicalShifts, List.flatMap_cons, List.length_append, List.length_map,
      Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      List.length_cons]
    change 2 ^ 2 + (physicalShifts q m L).length = _
    rw [ih]
    omega

lemma mem_physicalShifts (q m : ℕ) {L : List (Grid m)} {s : Grid m} (hs : s ∈ L)
    (carry : Fin 2 → Bool) : physicalShift q m s carry ∈ physicalShifts q m L := by
  exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨carry, by simp, rfl⟩⟩

lemma norm_physicalShifts {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (L : List (Grid m))
    (v : R2) (hv : v ∈ physicalShifts q m L) : ‖v‖ ≤ 2 / (q : ℝ) := by
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hv
  obtain ⟨carry, -, rfl⟩ := List.mem_map.mp hs
  exact norm_physicalShift hq hm s carry

def CoverState (A : Set R2) (n : ℕ) : Prop :=
  ∃ B : Finset (Grid (denominator n)), ∃ w : List R2,
    w.sum = 0 ∧ walkLength w ≤ lengthCap n ∧
    (1 : ℝ) / 100 - 4 * loss n ≤ (B.card : ℝ) / (denominator n : ℝ)^2 ∧
    ∀ i ∈ B, ∀ x ∈ cell (denominator n) i, ∃ z ∈ walkPoints w, x - z ∈ A

lemma initial_state {A : Set R2} (hA : IsOpen A) (hunit : A ⊆ unitSquare)
    (hvol : (1 : ENNReal) / 100 < volume A) : ∃ n, CoverState A n := by
  obtain ⟨n, B, hB, hBA⟩ := initial_grid hA hunit hvol
  refine ⟨n, B, [], rfl, ?_, ?_, ?_⟩
  · simpa [walkLength] using lengthCap_nonneg n
  · linarith only [hB, loss_nonneg n]
  · intro i hi x hx
    exact ⟨0, walk_zero [], by simpa using hBA i hi hx⟩

def cellFiber (q m : ℕ) (B : Finset (Grid (q*m))) (i : Grid q) : Finset (Grid m) :=
  Finset.univ.filter (fun k => refineGrid q m (i,k) ∈ B)

lemma coverage_after_shifts {A : Set R2} {q m : ℕ} [NeZero m] (hq : 0 < q) (hm : 0 < m)
    (B : Finset (Grid (q*m))) (C : Finset (Grid q)) (L : List (Grid m)) {w u : List R2}
    (hB : ∀ j ∈ B, ∀ y ∈ cell (q*m) j, ∃ z ∈ walkPoints w, y - z ∈ A)
    (hfull : ∀ i ∈ C, ∀ k : Grid m, ∃ s ∈ L, k - s ∈ cellFiber q m B i)
    (hU : ∀ v ∈ physicalShifts q m L, ∀ z ∈ walkPoints w, v + z ∈ walkPoints u) :
    ∀ i ∈ C, ∀ x ∈ cell q i, ∃ z ∈ walkPoints u, x - z ∈ A := by
  intro i hi x hx
  obtain ⟨k, hk⟩ := cell_refines hq hm i hx
  obtain ⟨s, hs, hsf⟩ := hfull i hi k
  obtain ⟨carry, hcarry⟩ := cell_shift i k s hk
  have hmem := mem_physicalShifts q m hs carry
  simp only [cellFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hsf
  obtain ⟨z, hz, hzA⟩ := hB (refineGrid q m (i,k-s)) hsf _ hcarry
  refine ⟨physicalShift q m s carry + z, hU _ hmem _ hz, ?_⟩
  have he : x - (physicalShift q m s carry + z) = (x - physicalShift q m s carry) - z := by abel
  rwa [he]

lemma density_after_shifts {q m : ℕ} (hq : 0 < q) (B : Finset (Grid (q*m)))
    (C : Finset (Grid q)) (p : ℝ)
    (hC : (∑ i : Grid q, (cellFiber q m B i).card / (Fintype.card (Grid m) : ℝ)) ≤
      (C.card : ℝ) + p * Fintype.card (Grid q)) :
    (B.card : ℝ) / ((q*m : ℕ) : ℝ)^2 ≤ (C.card : ℝ) / (q : ℝ)^2 + p := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (∑ i : Grid q, (cellFiber q m B i).card : ℝ) = (B.card : ℝ) := fiber_sum q m B
  rw [← Finset.sum_div, hs, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow] at hC
  have hl : (B.card : ℝ) / (m : ℝ)^2 / (q : ℝ)^2 =
      (B.card : ℝ) / ((q*m : ℕ) : ℝ)^2 := by
    rw [div_div, Nat.cast_mul, mul_pow, mul_comm ((m : ℝ)^2)]
  have hr : ((C.card : ℝ) + p * (q : ℝ)^2) / (q : ℝ)^2 =
      (C.card : ℝ) / (q : ℝ)^2 + p := by
    rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hqr.ne')]
  rw [← hl, ← hr]
  exact div_le_div_of_nonneg_right hC (sq_nonneg (q : ℝ))

lemma length_after_shifts (n : ℕ) (L : List (Grid (ratio n))) (w u : List R2)
    (hL : L.length = shiftCount n) (hw : walkLength w ≤ lengthCap (n+1))
    (hu : walkLength u ≤ ((physicalShifts (denominator n) (ratio n) L).length : ℝ) *
      (2 * (2 / (denominator n : ℝ)) + walkLength w)) :
    walkLength u ≤ lengthCap n := by
  have hchild := hw.trans (child_lengthCap n)
  rw [length_physicalShifts, hL, Nat.cast_mul, Nat.cast_ofNat] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (shift_lengthCap n))
  calc
    _ ≤ 2 * (2 / (denominator n : ℝ)) + 1 / (denominator n : ℝ) := add_le_add le_rfl hchild
    _ = _ := by ring

lemma lift_state {A : Set R2} (n : ℕ) (h : CoverState A (n+1)) :
    CoverState A n := by
  classical
  let q := denominator n
  let m := ratio n
  have hq : 0 < q := denominator_pos n
  have hm : 0 < m := ratio_pos n
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B, w, hw, hwl, hBd, hB⟩ := h
  change Finset (Grid (q*m)) at B
  have hshifts :
      (1 - loss n) ^ shiftCount n * (Fintype.card (Grid m) : ℝ) ≤ loss n := by
    rw [card_grid, Nat.cast_pow]
    exact enough_shifts n
  obtain ⟨L, hL, C, hC, hfull⟩ :=
    cover_blocks (cellFiber q m B) (loss n) (loss_nonneg n) (loss_le_one n) (shiftCount n) hshifts
  obtain ⟨u, hu, hul, hU⟩ :=
    loop_over_shifts w (physicalShifts q m L) hw (2 / (q : ℝ)) (norm_physicalShifts hq hm L)
  refine ⟨C, u, hu, length_after_shifts n L w u hL hwl hul, ?_,
    coverage_after_shifts hq hm B C L hB hfull hU⟩
  have hd := density_after_shifts hq B C (2 * loss n) hC
  change (1 : ℝ) / 100 - 4 * loss (n+1) ≤ (B.card : ℝ) / ((q*m : ℕ) : ℝ)^2 at hBd
  change (1 : ℝ) / 100 - 4 * loss n ≤ (C.card : ℝ) / (q : ℝ)^2
  rw [loss_succ] at hBd
  apply (add_le_add_iff_right (2 * loss n)).mp
  calc
    _ = (1 : ℝ) / 100 - 4 * (loss n / 2) := by ring
    _ ≤ _ := hBd.trans hd

end OMA.Mse4445539

open OMA.Mse4445539

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4445539.main) := by
  intro h
  let ε : ℝ := 1 / (2 * (denominator 0 : ℝ))
  have hε : 0 < ε := one_div_pos.mpr <| mul_pos (by norm_num) (by exact_mod_cast denominator_pos 0)
  obtain ⟨A, hA, hunit, hvol, havoids⟩ := h ε hε
  obtain ⟨N, hN⟩ := initial_state hA hunit hvol
  have h0 : CoverState A 0 := Nat.decreasingInduction'
    (fun n _ _ ih => lift_state n ih) (Nat.zero_le N) hN
  obtain ⟨B, w, -, hwl, hBd, hB⟩ := h0
  have hne : B.Nonempty := by
    by_contra hn
    have hb := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hb, Finset.card_empty, Nat.cast_zero, zero_div] at hBd
    linarith only [hBd, loss_le_initial 0]
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx⟩ := ball_in_cell (denominator_pos 0) i
  have hw : walkLength w ≤ 1 := by
    refine hwl.trans ?_
    norm_num [lengthCap, denominator]
  obtain ⟨γ, hγ, hγimage, hγlength⟩ := smooth_unit_walk w hw
  apply havoids γ hγ hγlength x
  intro y hy
  obtain ⟨z, hz, hzA⟩ := hB i hi y (hx hy)
  obtain ⟨t, ht, rfl⟩ := hγimage hz
  exact ⟨t, ht, y - γ t, hzA, by abel⟩
