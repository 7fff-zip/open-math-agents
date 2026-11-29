import OMAReductions.R_Erdos588_erdos_588_R2

-- Credit: @Oceanswave
/-! Iterative low-degree peeling for `k`-regular central-plane arrangements (`Erdos588.erdos_588.R2.H2`). -/

open scoped Classical

private lemma peel_core_k {α β : Type*} (I : α → β → Prop)
    (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (hε : 0 < ε) (V : Finset α) (W : Finset β) (hVpos : 0 < V.card)
    (hstar : ∀ v ∈ V, (k - 1) * (W.filter (fun w => I v w)).card ≤ V.card - 1)
    (hreg : ∀ w ∈ W, (V.filter (fun v => I v w)).card = k)
    (hdense : ε * (V.card : ℝ) ^ 2 < (W.card : ℝ)) :
    ∃ V' W', V' ⊆ V ∧ W' ⊆ W ∧
      (ε / 2) * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
      (ε / 2) * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = k) ∧
      (∀ v ∈ V', (ε / 2) * (V'.card : ℝ) ≤ ((W'.filter (fun w => I v w)).card : ℝ)) := by
  let η : ℝ := ε / 2
  let T : ℝ := η * (V.card : ℝ)
  have hη : 0 < η := by positivity
  have hVposR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  suffices hrec : ∀ m : ℕ, ∀ V' W', V'.card = m → V' ⊆ V → W' ⊆ W →
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = k) →
      (W.card : ℝ) - (W'.card : ℝ) ≤ T * ((V.card - V'.card : ℕ) : ℝ) →
      ∃ V'' W'', V'' ⊆ V ∧ W'' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V''.card : ℝ) ∧
        η * (V''.card : ℝ) ^ 2 < (W''.card : ℝ) ∧
        (∀ w ∈ W'', (V''.filter (fun v => I v w)).card = k) ∧
        (∀ v ∈ V'', η * (V''.card : ℝ) ≤ ((W''.filter (fun w => I v w)).card : ℝ)) by
    exact hrec V.card V W rfl Finset.Subset.rfl Finset.Subset.rfl hreg (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V' W' hm hV'V hW'W hreg' hloss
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
    · refine ⟨V', W', hV'V, hW'W, ?_, ?_, hreg', ?_⟩
      · have hdc : ∑ v ∈ V', (W'.filter (fun w => I v w)).card = k * W'.card := by
          calc ∑ v ∈ V', (W'.filter (fun w => I v w)).card
              = ∑ v ∈ V', ∑ w ∈ W', if I v w then 1 else 0 :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ w ∈ W', ∑ v ∈ V', if I v w then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ W', (V'.filter (fun v => I v w)).card :=
                Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
            _ = ∑ _w ∈ W', k := Finset.sum_congr rfl hreg'
            _ = k * W'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hpack : k * (k - 1) * W'.card ≤ V'.card * V.card := by
          calc k * (k - 1) * W'.card = (k - 1) * (k * W'.card) := by ring
            _ = (k - 1) * ∑ v ∈ V', (W'.filter (fun w => I v w)).card := by rw [hdc]
            _ = ∑ v ∈ V', (k - 1) * (W'.filter (fun w => I v w)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _v ∈ V', V.card := Finset.sum_le_sum fun v hv => by
                have hle1 : (W'.filter (fun w => I v w)).card ≤ (W.filter (fun w => I v w)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hW'W)
                have hst := hstar v (hV'V hv)
                have hmul := Nat.mul_le_mul_left (k - 1) hle1
                omega
            _ = V'.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
        have hkk1 : 1 ≤ k * (k - 1) := by
          have : 3 ≤ k - 1 := by omega
          nlinarith
        have hWle : W'.card ≤ V'.card * V.card :=
          (Nat.le_mul_of_pos_left W'.card (by omega : 0 < k * (k - 1))).trans hpack
        have hWleR : (W'.card : ℝ) ≤ (V'.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hWle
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
      have hV1card : V1.card < m := by
        rw [← hm]; exact Finset.card_erase_lt_of_mem hv0
      have hreg1 : ∀ w ∈ W1, (V1.filter (fun v => I v w)).card = k := by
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
        exact hreg' w hwW'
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
        ((Finset.filter_subset _ W').trans hW'W) hreg1 hloss1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R2.H2 := by
  intro k hk ε hε
  refine ⟨ε / 2, by positivity, 1, fun V W hN hstar hreg hdense => ?_⟩
  exact peel_core_k (fun v w : Fin 3 → ℝ => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    k hk ε hε V W (by omega) hstar hreg hdense
