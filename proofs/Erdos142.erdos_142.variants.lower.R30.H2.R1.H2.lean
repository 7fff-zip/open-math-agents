import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H2.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift s in [0, 2N) covers at least
|U| |A| / (2N) points of U (double counting). With L = log N >= 3 and m = ceil(2 L^3) + 1 <= L^4 shifts,
m |A| / (2N) > L, so fewer than N e^(-L) = 1 points are uncovered. The shift used in the statement
is 2N - s. -/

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

theorem iterate_seq_aux (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∃ s : ℕ → ℕ,
      ((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).card : ℝ)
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
    exact ⟨fun _ => 0, by simp⟩
  | succ q ih =>
    intro U hU
    obtain ⟨s, hR⟩ := ih U hU
    obtain ⟨t, ht⟩ := greedy_step_aux N A
      (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))) hN hA
      ((Finset.filter_subset _ _).trans hU)
    refine ⟨Function.update s q t, ?_⟩
    have hsub : U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))
        ⊆ (U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx.1, fun i hi => ?_⟩, ?_⟩
      · have h := hx.2 i (by omega)
        rwa [Function.update_of_ne (by omega)] at h
      · have h := hx.2 q (by omega)
        rwa [Function.update_self] at h
    have h1 : ((U.filter (fun x => ∀ i < q + 1,
          x + N ∉ A.image (fun b => Function.update s q t i + b))).card : ℝ)
        ≤ (((U.filter (fun x => ∀ i < q, x + N ∉ A.image (fun b => s i + b))).filter
          (fun x => x + N ∉ A.image (fun b => t + b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans h1 (le_trans ht (le_trans (mul_le_mul_of_nonneg_right hR hδ) (le_of_eq ?_)))
    rw [pow_succ]
    ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1.H2
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (3 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hL hN1 A hA hmass
  classical
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNne : (N : ℝ) ≠ 0 := hNR.ne'
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hL hmass ⊢
  have hLpos : (0 : ℝ) < L := by linarith
  have hAle : (A.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : A.card ≤ N)
  have hx0 : (0 : ℝ) ≤ 2 * L ^ 3 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2 * L ^ 3⌉₊ + 1 := ⟨_, rfl⟩
  have hm1 : 2 * L ^ 3 < m := by
    rw [hm]
    push_cast
    have := Nat.le_ceil (2 * L ^ 3)
    linarith
  have hm2 : (m : ℝ) ≤ 2 * L ^ 3 + 2 := by
    rw [hm]
    push_cast
    have := Nat.ceil_lt_add_one hx0
    linarith
  have hm4 : (m : ℝ) ≤ L ^ 4 := by
    have h1 : (27 : ℝ) ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL 3
      norm_num at this
      exact this
    have h2 : 3 * L ^ 3 ≤ L ^ 4 := by
      have : L ^ 4 = L * L ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hL (by positivity)
    linarith
  obtain ⟨s, hR⟩ := iterate_seq_aux N A hN0 hA m (Finset.Icc 1 N) (subset_refl _)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc] at hR
  have hδle : 1 - (A.card : ℝ) / (2 * N) ≤ Real.exp (-((A.card : ℝ) / (2 * N))) := by
    have := Real.add_one_le_exp (-((A.card : ℝ) / (2 * N)))
    linarith
  have hδ0 : 0 ≤ 1 - (A.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hmass' : (N : ℝ) < A.card * L ^ 2 := by
    rwa [div_lt_iff₀ (by positivity)] at hmass
  have hqδ : L < (m : ℝ) * ((A.card : ℝ) / (2 * N)) := by
    have e : (m : ℝ) * ((A.card : ℝ) / (2 * N)) = (m : ℝ) * A.card / (2 * N) := by ring
    rw [e, lt_div_iff₀ (by linarith)]
    have h1 : 2 * L ^ 3 * (A.card : ℝ) ≤ (m : ℝ) * A.card :=
      mul_le_mul_of_nonneg_right hm1.le (Nat.cast_nonneg _)
    have h2 : L * (2 * (N : ℝ)) < L * (2 * (A.card * L ^ 2)) :=
      mul_lt_mul_of_pos_left (by linarith) hLpos
    nlinarith
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < m, x + N ∉ A.image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < m, x + N ∉ A.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ m := hR
      _ ≤ N * Real.exp (-((A.card : ℝ) / (2 * N))) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle _) hNR.le
      _ = N * Real.exp ((m : ℝ) * (-((A.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ < N * Real.exp (-L) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hNR
      _ = 1 := by
          rw [hLdef, Real.exp_neg, Real.exp_log hNR]
          exact mul_inv_cancel₀ hNne
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i < m, x + N ∉ A.image (fun b => s i + b))) = ∅ := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i < m, x + N ∉ A.image (fun b => s i + b))).card < 1 := by
      exact_mod_cast hsmall
    exact Finset.card_eq_zero.mp (by omega)
  refine ⟨m, hm4, fun c => 2 * N - s c.val, fun x hx => ?_⟩
  have hcov : ∃ i, i < m ∧ x + N ∈ A.image (fun b => s i + b) := by
    by_contra hcon
    push_neg at hcon
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ i < m, x + N ∉ A.image (fun b => s i + b)) :=
      Finset.mem_filter.mpr ⟨hx, hcon⟩
    rw [hzero] at hmem
    simp at hmem
  obtain ⟨i, hi, hin⟩ := hcov
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hin
  have hx' := Finset.mem_Icc.mp hx
  refine ⟨⟨i, hi⟩, b, hb, ?_⟩
  show x + (2 * N - s i) = b + N
  omega
