import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R6.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R6.H2.R2.H2.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift s in [0, 2N) covers at least
|U| |S| / (2N) points of U (double counting). After q = ceil(2 N log N / |S|) + 1 shifts fewer than
N e^(-log N) = 1 points are uncovered, and q <= (2N/|S|)(1 + log N) since 2N/|S| >= 2. The shifts in
the statement are 2N - s. -/

theorem greedy_step_aux : ∀ (N : ℕ) (S U : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
    U ⊆ Finset.Icc 1 N →
    ∃ t : ℕ, ((U.filter fun x => x + N ∉ S.image (fun b => t + b)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N)) := by
  classical
  intro N S U hN hS hU
  have hfib : ∀ x ∈ U, ((Finset.range (2 * N)).filter
      (fun t => x + N ∈ S.image (fun b => t + b))).card = S.card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    have he : (Finset.range (2 * N)).filter (fun t => x + N ∈ S.image (fun b => t + b))
        = S.image (fun b => x + N - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, b, hb, h⟩
        exact ⟨b, hb, by omega⟩
      · rintro ⟨b, hb, h⟩
        have hb' := Finset.mem_Icc.mp (hS hb)
        exact ⟨by omega, b, hb, by omega⟩
    rw [he, Finset.card_image_of_injOn]
    intro b hb b' hb' h
    have h1 := Finset.mem_Icc.mp (hS hb)
    have h2 := Finset.mem_Icc.mp (hS hb')
    simp only at h
    omega
  have key : ∑ t ∈ Finset.range (2 * N),
      (U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card = U.card * S.card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.range (2 * N)) (t := U) (fun t x => x + N ∈ S.image (fun b => t + b))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    rw [e, Finset.sum_congr rfl hfib]
    simp
  have hNR : (0 : ℝ) < 2 * N := by positivity
  have hcancel : (2 * (N : ℝ)) * ((U.card : ℝ) * S.card / (2 * N)) = U.card * S.card := by
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N))
    (f := fun _ => (U.card : ℝ) * S.card / (2 * N))
    (g := fun t => ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ))
    (Finset.nonempty_range_iff.mpr (by omega)) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, key]
      push_cast
      rw [hcancel])
  refine ⟨t, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun x => x + N ∈ S.image (fun b => t + b))
  have hsplitR : ((U.filter (fun x => x + N ∈ S.image (fun b => t + b))).card : ℝ)
      + ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) = U.card := by
    exact_mod_cast hsplit
  have hring : (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * N))
      = U.card - (U.card : ℝ) * S.card / (2 * N) := by ring
  rw [hring]
  show ((U.filter (fun x => ¬ x + N ∈ S.image (fun b => t + b))).card : ℝ) ≤ _
  linarith

theorem iterate_cover_aux (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∃ T : Finset ℕ, T.card ≤ q ∧
      ((U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * N)) ^ q := by
  classical
  have hδ : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    have h1 : (A.card : ℝ) ≤ N := by exact_mod_cast (by omega : A.card ≤ N)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  intro q
  induction q with
  | zero =>
    intro U hU
    exact ⟨∅, by simp, by simp⟩
  | succ q ih =>
    intro U hU
    obtain ⟨T, hT, hR⟩ := ih U hU
    obtain ⟨t, ht⟩ := greedy_step_aux N A
      (U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))) hN hA
      ((Finset.filter_subset _ _).trans hU)
    refine ⟨insert t T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : U.filter (fun x => ∀ t' ∈ insert t T, x + N ∉ A.image (fun b => t' + b))
        ⊆ (U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hx.1, fun t' ht' => hx.2 t' (Finset.mem_insert_of_mem ht')⟩,
        hx.2 t (Finset.mem_insert_self _ _)⟩
    have h1 : ((U.filter (fun x => ∀ t' ∈ insert t T,
        x + N ∉ A.image (fun b => t' + b))).card : ℝ)
        ≤ (((U.filter (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans h1 (le_trans ht (le_trans (mul_le_mul_of_nonneg_right hR hδ) (le_of_eq ?_)))
    rw [pow_succ]
    ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1.H2 := by
  intro N A hN hA hApos
  classical
  have hN0 : 0 < N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by linarith)
  have hAR : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hAne : (A.card : ℝ) ≠ 0 := hAR.ne'
  have hAle : (A.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : A.card ≤ N)
  have hx0 : 0 ≤ 2 * (N : ℝ) * Real.log N / A.card :=
    div_nonneg (mul_nonneg (by linarith) hlog0) hAR.le
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 * (N : ℝ) * Real.log N / A.card⌉₊ + 1 := ⟨_, rfl⟩
  have hq1 : 2 * (N : ℝ) * Real.log N / A.card < q := by
    rw [hq]
    push_cast
    have := Nat.le_ceil (2 * (N : ℝ) * Real.log N / A.card)
    linarith
  have hq2 : (q : ℝ) ≤ 2 * (N : ℝ) * Real.log N / A.card + 2 := by
    rw [hq]
    push_cast
    have := Nat.ceil_lt_add_one hx0
    linarith
  obtain ⟨T, hT, hR⟩ := iterate_cover_aux N A hN0 hA q (Finset.Icc 1 N) (subset_refl _)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc] at hR
  have hδpos : (0 : ℝ) < (A.card : ℝ) / (2 * N) := div_pos hAR (by linarith)
  have hδle : 1 - (A.card : ℝ) / (2 * N) ≤ Real.exp (-((A.card : ℝ) / (2 * N))) := by
    have := Real.add_one_le_exp (-((A.card : ℝ) / (2 * N)))
    linarith
  have hδ0 : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hqδ : Real.log N < q * ((A.card : ℝ) / (2 * N)) := by
    have h := mul_lt_mul_of_pos_right hq1 hδpos
    have e : 2 * (N : ℝ) * Real.log N / A.card * ((A.card : ℝ) / (2 * N)) = Real.log N := by
      field_simp
    linarith
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((A.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle q) (by linarith)
      _ = N * Real.exp (q * (-((A.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ < N * Real.exp (-Real.log N) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by linarith)
      _ = 1 := by
          rw [Real.exp_neg, Real.exp_log (by linarith)]
          exact mul_inv_cancel₀ hNne
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b))).card < 1 := by
      exact_mod_cast hsmall
    omega
  refine ⟨T.image (fun t => 2 * N - t), ?_, fun x hx => ?_⟩
  · have hc : ((T.image (fun t => 2 * N - t)).card : ℝ) ≤ q := by
      exact_mod_cast (Finset.card_image_le.trans hT)
    have h2 : (2 : ℝ) ≤ 2 * N / A.card := by
      rw [le_div_iff₀ hAR]
      linarith
    have e : 2 * (N : ℝ) / A.card * (1 + Real.log N)
        = 2 * N * Real.log N / A.card + 2 * N / A.card := by ring
    rw [e]
    linarith
  · by_contra hcon
    push_neg at hcon
    have hx' := Finset.mem_Icc.mp hx
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ t ∈ T, x + N ∉ A.image (fun b => t + b)) := by
      refine Finset.mem_filter.mpr ⟨hx, fun t ht hin => ?_⟩
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hin
      exact hcon (2 * N - t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩) b hb (by omega)
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hmem
    simp at hmem
