import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R51.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R51.H1.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift s in [0, 2N) covers at least
|U| |S| / (2N) points of U (double counting). After q shifts with q |S| >= 2N at most N / e <= N / 2
points are uncovered; A is the covered set, with x + N = b + s_j. -/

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1.H1 := by
  intro N q S hN0 hS hmass
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hAle : (S.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : S.card ≤ N)
  obtain ⟨s, hR⟩ := iterate_seq_aux N S hN0 hS q (Finset.Icc 1 N) (subset_refl _)
  have hIcc : ((Finset.Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  rw [hIcc] at hR
  have hδle : 1 - (S.card : ℝ) / (2 * N) ≤ Real.exp (-((S.card : ℝ) / (2 * N))) := by
    have := Real.add_one_le_exp (-((S.card : ℝ) / (2 * N)))
    linarith
  have hδ0 : 0 ≤ 1 - (S.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hmassR : 2 * (N : ℝ) ≤ (q : ℝ) * S.card := by exact_mod_cast hmass
  have hqδ : (1 : ℝ) ≤ q * ((S.card : ℝ) / (2 * N)) := by
    have e : (q : ℝ) * ((S.card : ℝ) / (2 * N)) = (q : ℝ) * S.card / (2 * N) := by ring
    rw [e, le_div_iff₀ (by linarith)]
    linarith
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have h1 := Real.exp_one_gt_d9
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ) ≤ N / 2 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (S.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((S.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle q) hNR.le
      _ = N * Real.exp (q * (-((S.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ ≤ N * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hNR.le
      _ ≤ N * (1 / 2) := mul_le_mul_of_nonneg_left he1 hNR.le
      _ = N / 2 := by ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
    (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))
  rw [Nat.card_Icc] at hsplit
  have hsplitR : (((Finset.Icc 1 N).filter
        (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ)
      + (((Finset.Icc 1 N).filter
        (fun x => ¬ ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ) = N := by
    have h : ((Finset.Icc 1 N).filter
          (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card
        + ((Finset.Icc 1 N).filter
          (fun x => ¬ ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card = N := by omega
    exact_mod_cast h
  refine ⟨fun _ => N, fun i => s i.val, (Finset.Icc 1 N).filter
    (fun x => ¬ ∀ i < q, x + N ∉ S.image (fun b => s i + b)), Finset.filter_subset _ _, ?_, ?_⟩
  · have h : (N : ℝ) ≤ 2 * (((Finset.Icc 1 N).filter
        (fun x => ¬ ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ) := by linarith
    exact_mod_cast h
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hnot⟩ := hx
    push_neg at hnot
    obtain ⟨i, hi, hin⟩ := hnot
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hin
    refine ⟨⟨i, hi⟩, b, hb, ?_⟩
    show x + N = b + s i
    omega
