import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3

-- Credit: @Oceanswave
/-! Iterative low-degree peeling for unit dot-product configurations (`Erdos101.erdos_101.R8.H2.R3.H2`). -/

open EuclideanGeometry
open scoped Classical

private lemma polar_unique_of_two_pts {p1 p2 u1 u2 : ℝ²} (hpne : p1 ≠ p2)
    (h11 : p1 0 * u1 0 + p1 1 * u1 1 = 1) (h21 : p2 0 * u1 0 + p2 1 * u1 1 = 1)
    (h12 : p1 0 * u2 0 + p1 1 * u2 1 = 1) (h22 : p2 0 * u2 0 + p2 1 * u2 1 = 1) :
    u1 = u2 := by
  set D := p1 0 * p2 1 - p1 1 * p2 0
  by_cases hD : D = 0
  · exfalso
    have hp1ne : p1 0 ≠ 0 ∨ p1 1 ≠ 0 := by
      by_contra h; push Not at h
      rw [h.1, h.2] at h11; norm_num at h11
    apply hpne
    ext i
    fin_cases i
    · change p1 0 = p2 0
      rcases hp1ne with hx | hy
      · have heq : p1 0 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 0 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination u1 1 * hD
        rw [h21, h11] at heq; linarith
      · have h1y : p1 1 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 1 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination -u1 0 * hD
        rw [h21, h11] at h1y
        have hp12 : p1 1 = p2 1 := by linarith
        have hmul : (p1 0 - p2 0) * p1 1 = 0 := by linear_combination hD + p1 0 * hp12
        have h0 := (mul_eq_zero.mp hmul).resolve_right hy
        linarith
    · change p1 1 = p2 1
      rcases hp1ne with hx | hy
      · have hx' : p1 0 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 0 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination u1 1 * hD
        rw [h21, h11] at hx'
        have hp0 : p1 0 = p2 0 := by linarith
        have hmul : p1 0 * (p2 1 - p1 1) = 0 := by linear_combination hD - p1 1 * hp0
        have h0 := (mul_eq_zero.mp hmul).resolve_left hx
        linarith
      · have h1y : p1 1 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 1 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination -u1 0 * hD
        rw [h21, h11] at h1y; linarith
  · have h0 : D * (u1 0 - u2 0) = 0 := by
      linear_combination p2 1 * (h11 - h12) - p1 1 * (h21 - h22)
    have h1 : D * (u1 1 - u2 1) = 0 := by
      linear_combination -p2 0 * (h11 - h12) + p1 0 * (h21 - h22)
    have hu0 : u1 0 = u2 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hD)
    have hu1 : u1 1 = u2 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hD)
    ext i; fin_cases i <;> assumption

private lemma peel_core {α β : Type*} (I : α → β → Prop)
    (ε : ℝ) (hε : 0 < ε) (V : Finset α) (W : Finset β) (hVpos : 0 < V.card)
    (hstar : ∀ v ∈ V, 3 * (W.filter (fun w => I v w)).card ≤ V.card - 1)
    (h4 : ∀ w ∈ W, (V.filter (fun v => I v w)).card = 4)
    (hdense : ε * (V.card : ℝ) ^ 2 < (W.card : ℝ)) :
    ∃ V' W', V' ⊆ V ∧ W' ⊆ W ∧
      (ε / 2) * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
      (ε / 2) * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = 4) ∧
      (∀ v ∈ V', (ε / 2) * (V'.card : ℝ) ≤ ((W'.filter (fun w => I v w)).card : ℝ)) := by
  let η : ℝ := ε / 2
  let T : ℝ := η * (V.card : ℝ)
  have hη : 0 < η := by positivity
  have hVposR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  suffices hrec : ∀ k : ℕ, ∀ V' W', V'.card = k → V' ⊆ V → W' ⊆ W →
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = 4) →
      (W.card : ℝ) - (W'.card : ℝ) ≤ T * ((V.card - V'.card : ℕ) : ℝ) →
      ∃ V'' W'', V'' ⊆ V ∧ W'' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V''.card : ℝ) ∧
        η * (V''.card : ℝ) ^ 2 < (W''.card : ℝ) ∧
        (∀ w ∈ W'', (V''.filter (fun v => I v w)).card = 4) ∧
        (∀ v ∈ V'', η * (V''.card : ℝ) ≤ ((W''.filter (fun w => I v w)).card : ℝ)) by
    exact hrec V.card V W rfl Finset.Subset.rfl Finset.Subset.rfl h4 (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V' W' hk hV'V hW'W h4' hloss
    have hV'le : V'.card ≤ V.card := Finset.card_le_card hV'V
    have hV'leR : (V'.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hV'le
    have hW'gt : η * (V.card : ℝ) ^ 2 < (W'.card : ℝ) := by
      have hdiff : ((V.card - V'.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Nat.sub_le V.card V'.card
      have hTle : T * ((V.card - V'.card : ℕ) : ℝ) ≤ T * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      have hTV : T * (V.card : ℝ) = (ε / 2) * (V.card : ℝ) ^ 2 := by dsimp [T, η]; ring
      dsimp only [η]
      linarith
    by_cases hmin : ∀ v ∈ V', T ≤ ((W'.filter (fun w => I v w)).card : ℝ)
    · refine ⟨V', W', hV'V, hW'W, ?_, ?_, h4', ?_⟩
      · have hdc : ∑ v ∈ V', (W'.filter (fun w => I v w)).card = 4 * W'.card := by
          calc ∑ v ∈ V', (W'.filter (fun w => I v w)).card
              = ∑ v ∈ V', ∑ w ∈ W', if I v w then 1 else 0 :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ w ∈ W', ∑ v ∈ V', if I v w then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ W', (V'.filter (fun v => I v w)).card :=
                Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
            _ = ∑ _w ∈ W', 4 := Finset.sum_congr rfl h4'
            _ = 4 * W'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have h12 : 12 * W'.card ≤ V'.card * V.card := by
          calc 12 * W'.card = 3 * (4 * W'.card) := by ring
            _ = 3 * ∑ v ∈ V', (W'.filter (fun w => I v w)).card := by rw [hdc]
            _ = ∑ v ∈ V', 3 * (W'.filter (fun w => I v w)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _v ∈ V', V.card := Finset.sum_le_sum fun v hv => by
                have hle1 : (W'.filter (fun w => I v w)).card ≤ (W.filter (fun w => I v w)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hW'W)
                have hst := hstar v (hV'V hv)
                omega
            _ = V'.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
        have h12R : (12 : ℝ) * (W'.card : ℝ) ≤ (V'.card : ℝ) * (V.card : ℝ) := by exact_mod_cast h12
        nlinarith
      · have hsq : (V'.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith
        nlinarith
      · intro v hv
        have h1 := hmin v hv
        have h2 : η * (V'.card : ℝ) ≤ T := mul_le_mul_of_nonneg_left hV'leR hη.le
        linarith
    · push Not at hmin
      obtain ⟨v0, hv0, hdeg_lt⟩ := hmin
      let V1 := V'.erase v0
      let W1 := W'.filter (fun w => ¬ I v0 w)
      have hV1card : V1.card < k := by
        rw [← hk]; exact Finset.card_erase_lt_of_mem hv0
      have h41 : ∀ w ∈ W1, (V1.filter (fun v => I v w)).card = 4 := by
        intro w hw
        obtain ⟨hwW', hnot⟩ := Finset.mem_filter.mp hw
        have heq : V1.filter (fun v => I v w) = V'.filter (fun v => I v w) := by
          ext v
          simp only [V1, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hv⟩, hI⟩; exact ⟨hv, hI⟩
          · rintro ⟨hv, hI⟩
            exact ⟨⟨fun h => hnot (h ▸ hI), hv⟩, hI⟩
        rw [heq]
        exact h4' w hwW'
      have hsplit : W1.card + (W'.filter (fun w => I v0 w)).card = W'.card := by
        dsimp only [W1]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _w ∈ W', 1
        · refine Finset.sum_congr rfl fun w _ => by by_cases h : I v0 w <;> simp [h]
        · simp
      have hsub1 : V.card - V1.card = (V.card - V'.card) + 1 := by
        have hpos' : 1 ≤ V'.card := Finset.card_pos.mpr ⟨v0, hv0⟩
        have her : V1.card = V'.card - 1 := Finset.card_erase_of_mem hv0
        omega
      have hloss1 : (W.card : ℝ) - (W1.card : ℝ) ≤ T * ((V.card - V1.card : ℕ) : ℝ) := by
        have hsplitR : (W1.card : ℝ) + ((W'.filter (fun w => I v0 w)).card : ℝ) = (W'.card : ℝ) := by
          exact_mod_cast hsplit
        have hsubR : ((V.card - V1.card : ℕ) : ℝ) = ((V.card - V'.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsub1
        rw [hsubR]
        nlinarith
      exact ih V1.card hV1card V1 W1 rfl ((Finset.erase_subset v0 V').trans hV'V)
        ((Finset.filter_subset _ W').trans hW'W) h41 hloss1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, 1, fun P U hN hU4 hdense => ?_⟩
  have hstar : ∀ p ∈ P, 3 * (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ P.card - 1 := by
    intro p hp
    let Up := U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)
    let stars : ℝ² → Finset ℝ² := fun u => (P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).erase p
    have hdisj : (Up : Set ℝ²).PairwiseDisjoint stars := by
      intro u1 hu1 u2 hu2 hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      exact hne (polar_unique_of_two_pts hqp.symm
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hq1').2
        (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hq2').2)
    have hcard : ∀ u ∈ Up, (stars u).card = 3 := by
      intro u hu
      obtain ⟨huU, hpu⟩ := Finset.mem_filter.mp hu
      have hmem : p ∈ P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) := Finset.mem_filter.mpr ⟨hp, hpu⟩
      dsimp only [stars]
      rw [Finset.card_erase_of_mem hmem, hU4 u huU]
    have hsub : Up.biUnion stars ⊆ P.erase p := by
      intro q hq
      obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqu'⟩ := Finset.mem_erase.mp hqu
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqu').1⟩
    calc 3 * Up.card = ∑ u ∈ Up, (stars u).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Up.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (P.erase p).card := Finset.card_le_card hsub
      _ = P.card - 1 := Finset.card_erase_of_mem hp
  exact peel_core (fun p u : ℝ² => p 0 * u 0 + p 1 * u 1 = 1) ε hε P U (by omega) hstar hU4 hdense
