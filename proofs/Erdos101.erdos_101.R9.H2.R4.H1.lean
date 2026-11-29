import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4

-- Credit: @Oceanswave
/-! 3D cross-product pair-packing and star degree cap (`Erdos101.erdos_101.R9.H2.R4.H1`). -/

open scoped Classical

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

private lemma orthog_proportional_to_cross {u v w : Fin 3 → ℝ} (hv : v ≠ 0)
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
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination v 1 * hwu - u 1 * hwv
  have h12 : w 1 * c 2 - w 2 * c 1 = 0 := by
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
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

private lemma plane_unique_of_two_vecs {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v)
    (hw2 : w2 ≠ 0) (hWind : w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    w1 = w2 := by
  by_contra hne
  obtain ⟨s1, hs1⟩ := orthog_proportional_to_cross hv hind h1u h1v
  obtain ⟨s2, hs2⟩ := orthog_proportional_to_cross hv hind h2u h2v
  have hs2ne : s2 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hs2; exact hw2 hs2
  apply hWind hne (s1 / s2)
  rw [hs1, hs2, smul_smul, div_mul_cancel₀ s1 hs2ne]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4.H1 := by
  intro V W hV0 hVind hW4 hWind
  constructor
  · let pairs : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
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
      exact hne (plane_unique_of_two_vecs (hV0 _ hvV) (hVind _ huV _ hvV huv)
        (hW4 w2 hw2).1 (fun h => hWind w1 hw1 w2 hw2 h) h1u h1v h2u h2v)
    have hcard : ∀ w ∈ W, (pairs w).card = 12 := fun w hw => by
      dsimp only [pairs]
      rw [Finset.offDiag_card, (hW4 w hw).2]
    have hsub : W.biUnion pairs ⊆ V.offDiag := by
      intro uv huv
      obtain ⟨w, _, huvw⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huvw
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hne⟩
    calc 12 * W.card = ∑ w ∈ W, (pairs w).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (W.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ V.offDiag.card := Finset.card_le_card hsub
      _ = V.card * V.card - V.card := Finset.offDiag_card (s := V)
      _ = V.card * (V.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro v hv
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
      exact hne (plane_unique_of_two_vecs (hV0 _ hv) (hVind _ huV _ hv huv)
        (hW4 w2 hw2W).1 (fun h => hWind w1 hw1W w2 hw2W h) h1u h1v h2u h2v)
    have hcard : ∀ w ∈ Wv, (stars w).card = 3 := fun w hw => by
      obtain ⟨hwW, hwv⟩ := Finset.mem_filter.mp hw
      have hmem : v ∈ V.filter (fun u => w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0) :=
        Finset.mem_filter.mpr ⟨hv, hwv⟩
      dsimp only [stars]
      rw [Finset.card_erase_of_mem hmem, (hW4 w hwW).2]
    have hsub : Wv.biUnion stars ⊆ V.erase v := by
      intro u hu
      obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨huv, huw'⟩ := Finset.mem_erase.mp huw
      exact Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp huw').1⟩
    calc 3 * Wv.card = ∑ w ∈ Wv, (stars w).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Wv.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (V.erase v).card := Finset.card_le_card hsub
      _ = V.card - 1 := Finset.card_erase_of_mem hv
