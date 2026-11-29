import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R1
-- Credit: @tsik2011-dev

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1.H2 := by
  intro K
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 131 + K + 1049 * (K + 3) * (K + 1) := ⟨_, rfl⟩
  refine ⟨M, ?_⟩
  intro S _hne hcard hnot
  by_contra hcon
  have hbig : ∀ w ∈ S, M < w := fun w hw => Nat.lt_of_not_le (fun h => hcon ⟨w, hw, h⟩)
  obtain ⟨c, hc_def⟩ : ∃ c : ℚ, c = 1049 * ((K : ℚ) + 1) := ⟨_, rfl⟩
  have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
  have hc : 0 < c := by
    rw [hc_def]
    positivity
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℚ, δ = 1 / c := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ_def]
    positivity
  have hδc : δ * c = 1 := by
    rw [hδ_def]
    exact one_div_mul_cancel hc.ne'
  have hsK : (S.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hcard
  have hMq : (M : ℚ) = 131 + (K : ℚ) + 1049 * ((K : ℚ) + 3) * ((K : ℚ) + 1) := by
    rw [hM]
    push_cast
    ring
  have h2Kδ : 2 * (K : ℚ) * δ ≤ 4 / 2097 := by
    have e : 2 * (K : ℚ) * δ * c = 2 * (K : ℚ) := by rw [mul_assoc, hδc, mul_one]
    have h : 2 * (K : ℚ) * δ * c ≤ 4 / 2097 * c := by
      rw [e, hc_def]
      linarith
    exact le_of_mul_le_mul_right h hc
  have hpow : ∀ n : ℕ, n ≤ K → (1 + δ) ^ n ≤ 1 + 2 * (n : ℚ) * δ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hn' : (n : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : n ≤ K)
      have h1 : 2 * (n : ℚ) * δ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hδ0]
      have h2 : δ * (2 * (n : ℚ) * δ) ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 hδ0
      calc (1 + δ) ^ (n + 1) = (1 + δ) ^ n * (1 + δ) := pow_succ _ _
        _ ≤ (1 + 2 * (n : ℚ) * δ) * (1 + δ) := mul_le_mul_of_nonneg_right ih' (by linarith)
        _ ≤ 1 + 2 * ((n + 1 : ℕ) : ℚ) * δ := by
          push_cast
          nlinarith [h2]
  apply hnot
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := hbig z hz
    rw [hM] at h
    constructor <;> omega
  · have hfac : ∀ z ∈ S, (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ∧
        ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 1 + δ := by
      intro z hz
      have hz1 : (M : ℚ) + 1 ≤ (z : ℚ) := by exact_mod_cast Nat.succ_le_of_lt (hbig z hz)
      have hNn : (0 : ℚ) ≤ 1049 * ((K : ℚ) + 3) * ((K : ℚ) + 1) := by positivity
      have hD : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
      have h3 : (3 + (S.card : ℚ)) * c ≤ (3 + (K : ℚ)) * c :=
        mul_le_mul_of_nonneg_right (by linarith) hc.le
      have hN : (3 + (K : ℚ)) * c = 1049 * ((K : ℚ) + 3) * ((K : ℚ) + 1) := by
        rw [hc_def]
        ring
      have hDc : (3 + (S.card : ℚ)) * c ≤ (z : ℚ) - 2 - (S.card : ℚ) := by linarith
      refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
      rw [div_le_iff₀ hD]
      have h1 : δ * ((3 + (S.card : ℚ)) * c) ≤ δ * ((z : ℚ) - 2 - (S.card : ℚ)) :=
        mul_le_mul_of_nonneg_left hDc hδ0
      have h2 : δ * ((3 + (S.card : ℚ)) * c) = 3 + (S.card : ℚ) := by
        rw [mul_comm (3 + (S.card : ℚ)) c, ← mul_assoc, hδc, one_mul]
      have hexp : (1 + δ) * ((z : ℚ) - 2 - (S.card : ℚ)) =
          ((z : ℚ) - 2 - (S.card : ℚ)) + δ * ((z : ℚ) - 2 - (S.card : ℚ)) := by ring
      rw [hexp]
      linarith
    calc ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ ∏ _z ∈ S, (1 + δ) :=
          Finset.prod_le_prod (fun z hz => (hfac z hz).1) (fun z hz => (hfac z hz).2)
      _ = (1 + δ) ^ S.card := Finset.prod_const _
      _ ≤ 1 + 2 * (S.card : ℚ) * δ := hpow S.card hcard
      _ ≤ 1 + 2 * (K : ℚ) * δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hsK) hδ0]
      _ ≤ 2101 / 2097 := by linarith
