import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1.H2.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private def LineHasWitnesses (W B : Finset ℝ²) (χ : ℝ² → Fin 12) (L : AffineSubspace ℝ ℝ²) : Prop :=
  (∀ q ∈ B, q ∉ L) ∧
  ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
    ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
      line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
      line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]

private def HasSlopeSign (s : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < s * (x 0 - y 0) * (x 1 - y 1)

private def DirStep (s : ℝ) : Prop :=
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 6 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card → Uhi ⊆ W \ B →
    ∀ χ : ℝ² → Fin 12,
    ∀ A Ahi Adir : Finset (AffineSubspace ℝ ℝ²), Adir ⊆ Ahi → Ahi ⊆ A →
      ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) →
      (ρ / 4) * (W.card : ℝ) ^ 2 ≤ (Adir.card : ℝ) →
      (∀ L ∈ Adir, HasSlopeSign s L) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L) →
      (∀ L ∈ A, LineHasWitnesses W B χ L) →
      6 * A.card ≤ (W \ B).card * (W \ B).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := by
    intro h
    exact hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

private lemma six_mul_card_le {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) :
    6 * A.card ≤ U.card * U.card := by
  let S : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    if h : L ∈ A then
      let p₁ := (hA L h).choose
      let p₂ := (hA L h).choose_spec.2.choose
      let p₃ := (hA L h).choose_spec.2.choose_spec.2.choose
      {(p₁, p₂), (p₂, p₁), (p₁, p₃), (p₃, p₁), (p₂, p₃), (p₃, p₂)}
    else ∅
  have hS_sub : ∀ L ∈ A, S L ⊆ U ×ˢ U := by
    intro L hL
    dsimp [S]
    rw [dif_pos hL]
    have hp₁ := (hA L hL).choose_spec.1
    have hp₂ := (hA L hL).choose_spec.2.choose_spec.1
    have hp₃ := (hA L hL).choose_spec.2.choose_spec.2.choose_spec.1
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_product.mpr ⟨by assumption, by assumption⟩
  have hS_card : ∀ L ∈ A, (S L).card = 6 := by
    intro L hL
    dsimp [S]
    rw [dif_pos hL]
    obtain ⟨h12, h13, h23, -, -⟩ := (hA L hL).choose_spec.2.choose_spec.2.choose_spec.2
    have hcard6 : ∀ {a b c : ℝ²}, a ≠ b → a ≠ c → b ≠ c →
        ({(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} : Finset (ℝ² × ℝ²)).card = 6 := by
      intro a b c hab hac hbc
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    exact hcard6 h12 h13 h23
  have hS_mem : ∀ L ∈ A, ∀ z ∈ S L, z.1 ≠ z.2 ∧ line[ℝ, z.1, z.2] = L := by
    intro L hL z hz
    dsimp [S] at hz
    rw [dif_pos hL] at hz
    set p₁ := (hA L hL).choose
    set p₂ := (hA L hL).choose_spec.2.choose
    set p₃ := (hA L hL).choose_spec.2.choose_spec.2.choose
    obtain ⟨h12, h13, h23, hLeq, hp₃L⟩ := (hA L hL).choose_spec.2.choose_spec.2.choose_spec.2
    have hp₁L : p₁ ∈ line[ℝ, p₁, p₂] := left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ line[ℝ, p₁, p₂] := right_mem_affineSpan_pair ℝ p₁ p₂
    have hp₃L' : p₃ ∈ line[ℝ, p₁, p₂] := hLeq ▸ hp₃L
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h12, hLeq.symm⟩
    · exact ⟨h12.symm, (line_eq_of_mem_pair h12.symm hp₂L hp₁L).trans hLeq.symm⟩
    · exact ⟨h13, (line_eq_of_mem_pair h13 hp₁L hp₃L').trans hLeq.symm⟩
    · exact ⟨h13.symm, (line_eq_of_mem_pair h13.symm hp₃L' hp₁L).trans hLeq.symm⟩
    · exact ⟨h23, (line_eq_of_mem_pair h23 hp₂L hp₃L').trans hLeq.symm⟩
    · exact ⟨h23.symm, (line_eq_of_mem_pair h23.symm hp₃L' hp₂L).trans hLeq.symm⟩
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint S := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((hS_mem L₁ hL₁ z hz1).2.symm.trans (hS_mem L₂ hL₂ z hz2).2)
  have hsub : A.biUnion S ⊆ U ×ˢ U := Finset.biUnion_subset.mpr hS_sub
  have hcard : (A.biUnion S).card = 6 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hS_card, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  calc 6 * A.card = (A.biUnion S).card := hcard.symm
    _ ≤ (U ×ˢ U).card := Finset.card_le_card hsub
    _ = U.card * U.card := Finset.card_product U U

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]
    ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_lines_card_le {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ W, ∃ p₂ ∈ W, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ W.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ W.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]
    rw [dif_pos hLA]
    exact Finset.mem_image_of_mem _ (hA L hLA).choose_spec.1
  have hf_inj : Set.InjOn f S := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    have hL₁A : L₁ ∈ A := (Finset.mem_filter.mp hL₁).1
    have hL₂A : L₂ ∈ A := (Finset.mem_filter.mp hL₂).1
    have hconst₁ := (Finset.mem_filter.mp hL₁).2
    have hconst₂ := (Finset.mem_filter.mp hL₂).2
    dsimp [f] at hfeq
    rw [dif_pos hL₁A, dif_pos hL₂A] at hfeq
    set p₁ := (hA L₁ hL₁A).choose
    set p₂ := (hA L₁ hL₁A).choose_spec.2.choose
    obtain ⟨hne₁, hLeq₁⟩ := (hA L₁ hL₁A).choose_spec.2.choose_spec.2
    set q₁ := (hA L₂ hL₂A).choose
    set q₂ := (hA L₂ hL₂A).choose_spec.2.choose
    obtain ⟨hne₂, hLeq₂⟩ := (hA L₂ hL₂A).choose_spec.2.choose_spec.2
    have hp₁L : p₁ ∈ L₁ := hLeq₁.symm ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ L₁ := hLeq₁.symm ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have hq₁L : q₁ ∈ L₂ := hLeq₂.symm ▸ left_mem_affineSpan_pair ℝ q₁ q₂
    have hq₂L : q₂ ∈ L₂ := hLeq₂.symm ▸ right_mem_affineSpan_pair ℝ q₁ q₂
    ext r
    rw [hLeq₁, hLeq₂,
      line_coord_eq_of_pair hne₁ j (hconst₁ p₁ hp₁L p₂ hp₂L),
      line_coord_eq_of_pair hne₂ j (hconst₂ q₁ hq₁L q₂ hq₂L), hfeq]
  calc S.card ≤ (W.image (fun p => p j)).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ W.card := Finset.card_image_le

private lemma slope_trichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) :
    (∀ x ∈ L, ∀ y ∈ L, x 0 = y 0) ∨
    (∀ x ∈ L, ∀ y ∈ L, x 1 = y 1) ∨
    HasSlopeSign 1 L ∨ HasSlopeSign (-1) L := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0
      exact hne (by rw [sub_eq_zero.mp h0])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  by_cases h0 : p₂ 0 - p₁ 0 = 0
  · left
    intro x hx y hy
    obtain ⟨d, -, hd0, -⟩ := hdiff x hx y hy
    rw [h0, mul_zero] at hd0
    linarith
  · by_cases h1 : p₂ 1 - p₁ 1 = 0
    · right; left
      intro x hx y hy
      obtain ⟨d, -, -, hd1⟩ := hdiff x hx y hy
      rw [h1, mul_zero] at hd1
      linarith
    · rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hneg | hpos
      · right; right; right
        intro x hx y hy hne
        obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]
        have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne)
        nlinarith
      · right; right; left
        intro x hx y hy hne
        obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]
        have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne)
        nlinarith

/-- Positive-slope oblique subfamily of `Ahi` with density `ρ / 4` and `ρ ≤ 1 / 6`. -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique subfamily of `Ahi` with density `ρ / 4` and `ρ ≤ 1 / 6`. -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 C ρ hρ
  by_cases hρ_le : ρ ≤ 1 / 6
  · obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 C ρ hρ hρ_le
    obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 C ρ hρ hρ_le
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max (max N₁ N₂) (Nat.ceil (12 / ρ) + 1), ?_⟩
    intro W B Uhi hW h5 hB hBc hU χ A Ahi hAA hA1 hA2 hsum hUhi hAhi hA _
    have h6A : 6 * A.card ≤ (W \ B).card * (W \ B).card := by
      apply six_mul_card_le
      intro L hL
      obtain ⟨-, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, -⟩ := hA L hL
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩
    have hAhi_W : ∀ L ∈ Ahi, ∃ p₁ ∈ W, ∃ p₂ ∈ W, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
      intro L hL
      obtain ⟨-, p₁, hp₁, p₂, hp₂, -, -, h12, -, -, hLeq, -⟩ := hA L (hAA hL)
      exact ⟨p₁, (Finset.mem_sdiff.mp hp₁).1, p₂, (Finset.mem_sdiff.mp hp₂).1, h12, hLeq⟩
    let Av := Ahi.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
    let Ah := Ahi.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
    let Apos := Ahi.filter (fun L => HasSlopeSign 1 L)
    let Aneg := Ahi.filter (fun L => HasSlopeSign (-1) L)
    have hAv : Av.card ≤ W.card := axis_lines_card_le 0 hAhi_W
    have hAh : Ah.card ≤ W.card := axis_lines_card_le 1 hAhi_W
    have hcov : Ahi ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
      intro L hL
      obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hAhi_W L hL
      simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
      rcases slope_trichotomy hLeq with hv | hh | hp | hn
      · left; left; left; exact ⟨hL, hv⟩
      · left; left; right; exact ⟨hL, hh⟩
      · left; right; exact ⟨hL, hp⟩
      · right; exact ⟨hL, hn⟩
    have hcard_cov : Ahi.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
      calc Ahi.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
        _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
        _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
            have := Finset.card_union_le (Av ∪ Ah) Apos; omega
        _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
            have := Finset.card_union_le Av Ah; omega
    have hW_big : 12 / ρ ≤ (W.card : ℝ) := by
      have h1' : Nat.ceil (12 / ρ) ≤ W.card := by
        have := le_trans (le_max_right (max N₁ N₂) (Nat.ceil (12 / ρ) + 1)) hW
        omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hρ) hW_big
    have h2W : (2 : ℝ) * (W.card : ℝ) ≤ (ρ / 6) * (W.card : ℝ) ^ 2 := by
      have h12 : (12 : ℝ) ≤ (W.card : ℝ) * ρ := (div_le_iff₀ hρ).mp hW_big
      nlinarith
    have hsum_dir : (ρ / 2) * (W.card : ℝ) ^ 2 ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      have hcovR : (Ahi.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (Apos.card : ℝ) + (Aneg.card : ℝ) := by
        exact_mod_cast hcard_cov
      have hAvR : (Av.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hAv
      have hAhR : (Ah.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hAh
      linarith
    have hN1W : N₁ ≤ W.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hW
    have hN2W : N₂ ≤ W.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hW
    by_cases hpos_big : (ρ / 4) * (W.card : ℝ) ^ 2 ≤ (Apos.card : ℝ)
    · obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
        hN₁ W B Uhi hN1W h5 hB hBc hU χ A Ahi Apos (Finset.filter_subset _ _) hAA
          hA1 hA2 hpos_big (fun L hL => (Finset.mem_filter.mp hL).2) hsum hUhi hAhi hA h6A
      refine ⟨F, hF0, le_trans hFdeg (le_max_left d₁ d₂), ?_⟩
      have hmin : min c₁ c₂ ≤ c₁ := min_le_left c₁ c₂
      have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hneg_big : (ρ / 4) * (W.card : ℝ) ^ 2 ≤ (Aneg.card : ℝ) := by linarith
      obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
        hN₂ W B Uhi hN2W h5 hB hBc hU χ A Ahi Aneg (Finset.filter_subset _ _) hAA
          hA1 hA2 hneg_big (fun L hL => (Finset.mem_filter.mp hL).2) hsum hUhi hAhi hA h6A
      refine ⟨F, hF0, le_trans hFdeg (le_max_right d₁ d₂), ?_⟩
      have hmin : min c₁ c₂ ≤ c₂ := min_le_right c₁ c₂
      have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro W B Uhi hW _ _ _ _ χ A Ahi _ hA1 _ _ _ _ hA _
    have h6A : 6 * A.card ≤ (W \ B).card * (W \ B).card := by
      apply six_mul_card_le
      intro L hL
      obtain ⟨-, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, -⟩ := hA L hL
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩
    have hWB : (W \ B).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
    have h6AR : (6 : ℝ) * (A.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
      have h6N : 6 * A.card ≤ W.card * W.card :=
        le_trans h6A (Nat.mul_le_mul hWB hWB)
      have h6R : (6 * A.card : ℝ) ≤ (W.card * W.card : ℝ) := by exact_mod_cast h6N
      linarith [sq (W.card : ℝ)]
    have hW1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW
    have hW2 : (0 : ℝ) < (W.card : ℝ) ^ 2 := by positivity
    have hρ_gt : 1 / 6 < ρ := lt_of_not_ge hρ_le
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1
