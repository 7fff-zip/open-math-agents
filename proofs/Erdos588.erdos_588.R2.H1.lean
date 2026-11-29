import OMAReductions.R_Erdos588_erdos_588_R2

-- Credit: @Oceanswave
/-! Homogeneous projective `ℝ³` lift, star cap, and pair packing (`Erdos588.erdos_588.R2.H1`). -/

open EuclideanGeometry
open scoped Classical

private lemma homog_collinear_iff_cross_dot {a b : ℝ²} (hab : a ≠ b) :
    let w : Fin 3 → ℝ := ![a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0]
    w ≠ 0 ∧ ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0 := by
  intro w
  have hdiff : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i
    · change a 0 = b 0; linarith [h.1]
    · change a 1 = b 1; linarith [h.2]
  constructor
  · intro hw0
    have h0 : a 1 - b 1 = 0 := by simpa [w] using congrFun hw0 0
    have h1 : b 0 - a 0 = 0 := by simpa [w] using congrFun hw0 1
    rcases hdiff with hx | hy
    · exact hx h1
    · exact hy (by linarith)
  · intro p
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro hp
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
      rcases hdiff with hx | hy
      · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        ext i; fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 0 + ((p 0 - a 0) / (b 0 - a 0)) * b 0 = p 0
          field_simp [hx]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 1 + ((p 0 - a 0) / (b 0 - a 0)) * b 1 = p 1
          field_simp [hx]; linarith
      · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i; fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 0 + ((p 1 - a 1) / (b 1 - a 1)) * b 0 = p 0
          field_simp [hy]; linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 1 + ((p 1 - a 1) / (b 1 - a 1)) * b 1 = p 1
          field_simp [hy]; ring

private lemma homog_plane_collinear (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    Collinear ℝ {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0} := by
  by_cases h01 : w 0 = 0 ∧ w 1 = 0
  · have hw2 : w 2 ≠ 0 := by
      intro h2; apply hw; funext i; fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h2
    have hemp : {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0} = ∅ := by
      ext p; simp [h01.1, h01.2, hw2]
    rw [hemp]; exact collinear_empty ℝ ℝ²
  · have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 := not_and_or.mp h01
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    rcases hne with hw0 | hw1
    · refine ⟨(-w 2 / w 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
        (-w 1 / w 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
      intro p hp
      have hp' : w 0 * p 0 + w 1 * p 1 + w 2 = 0 := hp
      refine ⟨p 1, ?_⟩
      ext i; fin_cases i
      · simp; field_simp [hw0]; linarith
      · simp
    · refine ⟨(-w 2 / w 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
        (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (-w 0 / w 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
      intro p hp
      have hp' : w 0 * p 0 + w 1 * p 1 + w 2 = 0 := hp
      refine ⟨p 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simp; field_simp [hw1]; linarith

private lemma cross_ne_zero {u v : Fin 3 → ℝ} (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v) :
    let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    c ≠ 0 := by
  intro c hc
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [c] using congrFun hc 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [c] using congrFun hc 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [c] using congrFun hc 2
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h
    apply hv; funext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
  rcases hvne with hv0 | hv1 | hv2
  · refine hind (u 0 / v 0) ?_
    funext i; fin_cases i
    · change u 0 = u 0 / v 0 * v 0; field_simp [hv0]
    · change u 1 = u 0 / v 0 * v 1; field_simp [hv0]; linarith
    · change u 2 = u 0 / v 0 * v 2; field_simp [hv0]; linarith
  · refine hind (u 1 / v 1) ?_
    funext i; fin_cases i
    · change u 0 = u 1 / v 1 * v 0; field_simp [hv1]; linarith
    · change u 1 = u 1 / v 1 * v 1; field_simp [hv1]
    · change u 2 = u 1 / v 1 * v 2; field_simp [hv1]; linarith
  · refine hind (u 2 / v 2) ?_
    funext i; fin_cases i
    · change u 0 = u 2 / v 2 * v 0; field_simp [hv2]; linarith
    · change u 1 = u 2 / v 2 * v 1; field_simp [hv2]; linarith
    · change u 2 = u 2 / v 2 * v 2; field_simp [hv2]

private lemma orthog_prop_cross {u v w : Fin 3 → ℝ} (hv : v ≠ 0)
    (hind : ∀ t : ℝ, u ≠ t • v)
    (hwu : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
    (hwv : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) :
    let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    ∃ s : ℝ, w = s • c := by
  intro c
  have hcne : c ≠ 0 := cross_ne_zero hv hind
  have h01 : w 0 * c 1 - w 1 * c 0 = 0 := by
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination u 2 * hwv - v 2 * hwu
  have h02 : w 0 * c 2 - w 2 * c 0 = 0 := by
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val]
    linear_combination v 1 * hwu - u 1 * hwv
  have h12 : w 1 * c 2 - w 2 * c 1 = 0 := by
    simp only [c, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination u 0 * hwv - v 0 * hwu
  have hcomp : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra h; push Not at h
    apply hcne; funext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
  rcases hcomp with hc0 | hc1 | hc2
  · refine ⟨w 0 / c 0, ?_⟩
    funext i; fin_cases i
    · change w 0 = w 0 / c 0 * c 0; field_simp [hc0]
    · change w 1 = w 0 / c 0 * c 1; field_simp [hc0]; linarith
    · change w 2 = w 0 / c 0 * c 2; field_simp [hc0]; linarith
  · refine ⟨w 1 / c 1, ?_⟩
    funext i; fin_cases i
    · change w 0 = w 1 / c 1 * c 0; field_simp [hc1]; linarith
    · change w 1 = w 1 / c 1 * c 1; field_simp [hc1]
    · change w 2 = w 1 / c 1 * c 2; field_simp [hc1]; linarith
  · refine ⟨w 2 / c 2, ?_⟩
    funext i; fin_cases i
    · change w 0 = w 2 / c 2 * c 0; field_simp [hc2]; linarith
    · change w 1 = w 2 / c 2 * c 1; field_simp [hc2]; linarith
    · change w 2 = w 2 / c 2 * c 2; field_simp [hc2]

private lemma plane_unique_of_two {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v)
    (hw2 : w2 ≠ 0) (hWind : w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    w1 = w2 := by
  by_contra hne
  obtain ⟨s1, hs1⟩ := orthog_prop_cross hv hind h1u h1v
  obtain ⟨s2, hs2⟩ := orthog_prop_cross hv hind h2u h2v
  have hs2ne : s2 ≠ 0 := fun h0 => hw2 (by rw [h0, zero_smul] at hs2; exact hs2)
  apply hWind hne (s1 / s2)
  rw [hs1, hs2, smul_smul, div_mul_cancel₀ s1 hs2ne]

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R2.H1 := by
  intro k hk S hnc
  let lift : ℝ² → (Fin 3 → ℝ) := fun p => ![p 0, p 1, 1]
  have hlinj : Function.Injective lift := by
    intro p q heq; ext i; fin_cases i
    · simpa [lift] using congrFun heq 0
    · simpa [lift] using congrFun heq 1
  let V : Finset (Fin 3 → ℝ) := S.image lift
  have hVcard : V.card = S.card := Finset.card_image_of_injective S hlinj
  have hV0 : ∀ v ∈ V, v ≠ 0 := by
    intro v hv h0
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    have := congrFun h0 2
    simp [lift] at this
  have hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v := by
    intro u hu v hv huv t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    have h2 : (1 : ℝ) = t * 1 := by simpa [lift] using congrFun ht 2
    have ht1 : t = 1 := by linarith
    rw [ht1, one_smul] at ht
    exact huv ht
  have hVfilter : ∀ w : Fin 3 → ℝ,
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card =
        (S.filter (fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0)).card := by
    intro w
    have heq : (S.filter (fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0)).image lift =
        V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
      ext v; simp only [V, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpS, hp0⟩, rfl⟩; exact ⟨⟨p, hpS, rfl⟩, by simpa [lift] using hp0⟩
      · rintro ⟨⟨p, hpS, rfl⟩, hv0⟩; exact ⟨p, ⟨hpS, by simpa [lift] using hv0⟩, rfl⟩
    rw [← heq, Finset.card_image_of_injective _ hlinj]
  have hVlek : ∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k := by
    intro w hw
    rw [hVfilter w]
    by_contra hgt; push Not at hgt
    obtain ⟨Z, hZsub, hZk⟩ := Finset.exists_subset_card_eq
      (s := S.filter (fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0)) (n := k + 1) (by omega)
    have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) := Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
    have hZcol : Collinear ℝ (Z : Set ℝ²) :=
      (homog_plane_collinear w hw).subset fun p hp => (Finset.mem_filter.mp (hZsub hp)).2
    exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZk) hZcol
  let Lall : Finset (AffineSubspace ℝ ℝ²) := S.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])
  let Lfin : Finset (AffineSubspace ℝ ℝ²) := Lall.filter (fun L => (S.filter (fun p => p ∈ L)).card = k)
  have hlines_sub : linesWithPointsFor k (S : Set ℝ²) ⊆ (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨p, hpS, q, hqS, hpq, rfl⟩, hLcard⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hpS, hqS, hpq⟩, rfl⟩
    · have heq : (S.filter (fun x => x ∈ line[ℝ, p, q]) : Set ℝ²) = (↑line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) := by
        ext x; simp [and_comm]
      rw [← Set.ncard_coe_finset, heq]
      exact hLcard
  let wOf : AffineSubspace ℝ ℝ² → (Fin 3 → ℝ) := fun L =>
    if h : ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] then
      let a := h.choose
      let b := h.choose_spec.choose
      ![a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0]
    else 0
  have hwOf_spec : ∀ L ∈ Lfin, wOf L ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔
      (wOf L) 0 * p 0 + (wOf L) 1 * p 1 + (wOf L) 2 = 0 := by
    intro L hL
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL).1
    have hex : ∃ a b : ℝ², a ≠ b ∧ line[ℝ, ab.1, ab.2] = line[ℝ, a, b] :=
      ⟨ab.1, ab.2, (Finset.mem_offDiag.mp hab).2.2, rfl⟩
    have hsp := hex.choose_spec.choose_spec
    have hcr := homog_collinear_iff_cross_dot hsp.1
    dsimp only [wOf]
    rw [dif_pos hex]
    refine ⟨hcr.1, fun p => ?_⟩
    conv_lhs => rw [hsp.2]
    exact hcr.2 p
  let W : Finset (Fin 3 → ℝ) := Lfin.image wOf
  have hwOf_indep : ∀ L1 ∈ Lfin, ∀ L2 ∈ Lfin, L1 ≠ L2 → ∀ t : ℝ, wOf L1 ≠ t • wOf L2 := by
    intro L1 hL1 L2 hL2 hne t ht
    obtain ⟨hw1, hiff1⟩ := hwOf_spec L1 hL1
    obtain ⟨hw2, hiff2⟩ := hwOf_spec L2 hL2
    have ht0 : t ≠ 0 := fun h0 => hw1 (by rw [h0, zero_smul] at ht; exact ht)
    apply hne
    ext p
    rw [hiff1 p, hiff2 p]
    have h0 : (wOf L1) 0 = t * (wOf L2) 0 := by simpa using congrFun ht 0
    have h1 : (wOf L1) 1 = t * (wOf L2) 1 := by simpa using congrFun ht 1
    have h2 : (wOf L1) 2 = t * (wOf L2) 2 := by simpa using congrFun ht 2
    rw [h0, h1, h2]
    have hfac : t * (wOf L2) 0 * p 0 + t * (wOf L2) 1 * p 1 + t * (wOf L2) 2 =
        t * ((wOf L2) 0 * p 0 + (wOf L2) 1 * p 1 + (wOf L2) 2) := by ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h => h.resolve_left ht0, fun h => Or.inr h⟩
  have hwOf_inj : Set.InjOn wOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    by_contra hne
    exact hwOf_indep L1 hL1 L2 hL2 hne 1 (by simpa using heq)
  have hWk : ∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k := by
    intro w hw
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hw0, hiff⟩ := hwOf_spec L hL
    refine ⟨hw0, ?_⟩
    rw [hVfilter (wOf L)]
    have heq : S.filter (fun p => (wOf L) 0 * p 0 + (wOf L) 1 * p 1 + (wOf L) 2 = 0) =
        S.filter (fun p => p ∈ L) := by
      ext p; simp only [Finset.mem_filter, hiff p]
    rw [heq]
    exact (Finset.mem_filter.mp hL).2
  have hWind : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 := by
    intro w1 hw1 w2 hw2 hne t
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hw2
    have hLne : L1 ≠ L2 := fun h => hne (congrArg wOf h)
    exact hwOf_indep L1 hL1 L2 hL2 hLne t
  have hstar : ∀ v ∈ V, (k - 1) * (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ V.card - 1 := by
    intro v hv
    let Wv := W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    let stars : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) :=
      fun w => (V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)).erase v
    have hdisj : (Wv : Set (Fin 3 → ℝ)).PairwiseDisjoint stars := by
      intro w1 hw1 w2 hw2 hne
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
      obtain ⟨huv, hu1'⟩ := Finset.mem_erase.mp hu1
      obtain ⟨_, hu2'⟩ := Finset.mem_erase.mp hu2
      obtain ⟨hw1W, h1v⟩ := Finset.mem_filter.mp hw1
      obtain ⟨hw2W, h2v⟩ := Finset.mem_filter.mp hw2
      obtain ⟨huV, h1u⟩ := Finset.mem_filter.mp hu1'
      obtain ⟨_, h2u⟩ := Finset.mem_filter.mp hu2'
      exact hne (plane_unique_of_two (hV0 _ hv) (hVind _ huV _ hv huv)
        (hWk w2 hw2W).1 (fun h => hWind w1 hw1W w2 hw2W h) h1u h1v h2u h2v)
    have hcard : ∀ w ∈ Wv, (stars w).card = k - 1 := fun w hw => by
      obtain ⟨hwW, hwv⟩ := Finset.mem_filter.mp hw
      have hmem : v ∈ V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0) :=
        Finset.mem_filter.mpr ⟨hv, hwv⟩
      dsimp only [stars]
      rw [Finset.card_erase_of_mem hmem, (hWk w hwW).2]
    have hsub : Wv.biUnion stars ⊆ V.erase v := by
      intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨huv, huw'⟩ := Finset.mem_erase.mp huw
      exact Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp huw').1⟩
    calc (k - 1) * Wv.card = ∑ w ∈ Wv, (stars w).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Wv.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (V.erase v).card := Finset.card_le_card hsub
      _ = V.card - 1 := Finset.card_erase_of_mem hv
  have hpack : k * (k - 1) * W.card ≤ V.card * (V.card - 1) := by
    let pairs : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      fun w => (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).offDiag
    have hdisj : (W : Set (Fin 3 → ℝ)).PairwiseDisjoint pairs := by
      intro w1 hw1 w2 hw2 hne
      refine Finset.disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp huv1
      obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp huv2
      obtain ⟨huV, h1u⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hvV, h1v⟩ := Finset.mem_filter.mp hv1
      obtain ⟨_, h2u⟩ := Finset.mem_filter.mp hu2
      obtain ⟨_, h2v⟩ := Finset.mem_filter.mp hv2
      exact hne (plane_unique_of_two (hV0 _ hvV) (hVind _ huV _ hvV huv)
        (hWk w2 hw2).1 (fun h => hWind w1 hw1 w2 hw2 h) h1u h1v h2u h2v)
    have hcard : ∀ w ∈ W, (pairs w).card = k * (k - 1) := fun w hw => by
      dsimp only [pairs]
      rw [Finset.offDiag_card, (hWk w hw).2, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hsub : W.biUnion pairs ⊆ V.offDiag := by
      intro uv huv
      obtain ⟨w, _, huvw⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huvw
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hne⟩
    calc k * (k - 1) * W.card = ∑ w ∈ W, (pairs w).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (W.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ V.offDiag.card := Finset.card_le_card hsub
      _ = V.card * V.card - V.card := Finset.offDiag_card (s := V)
      _ = V.card * (V.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hWge : (linesWithPointsFor k (S : Set ℝ²)).ncard ≤ W.card := by
    have h1 := Set.ncard_le_ncard hlines_sub Lfin.finite_toSet
    rw [Set.ncard_coe_finset, ← Finset.card_image_of_injOn hwOf_inj] at h1
    exact h1
  exact ⟨V, W, hVcard, hV0, hVind, hVlek, hWk, hWind, hstar, hpack, hWge⟩
