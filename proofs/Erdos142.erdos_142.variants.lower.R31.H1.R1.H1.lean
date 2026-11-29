import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R31.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R31.H1.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift s in [0, 2N) covers at least
|U| |A| / (2N) points of U (double counting). With N = 2^j and q = j^4 shifts at most
N (1 - |A|/(2N))^q < 2^j e^(-j^2/2) <= 1 points are uncovered (j >= 3); colour x by a covering index. -/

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1.H1
  refine Filter.eventually_atTop.mpr ⟨3, fun j hj A hA hmass => ?_⟩
  classical
  have hjR : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hpow : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hmassR0 : ((2 ^ j : ℕ) : ℝ) < ((A.card * j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmass
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 2 ^ j := ⟨_, rfl⟩
  rw [← hNdef] at hA hpow hmassR0 ⊢
  have hmassR : (N : ℝ) < (A.card : ℝ) * (j : ℝ) ^ 2 := by
    have h := hmassR0
    push_cast at h
    exact h
  have hN0 : 0 < N := by rw [hNdef]; exact Nat.pow_pos (by norm_num)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hAle : (A.card : ℝ) ≤ N := by
    have h0 := Finset.card_le_card hA
    rw [Nat.card_Icc] at h0
    exact_mod_cast (by omega : A.card ≤ N)
  obtain ⟨s, hR⟩ := iterate_seq_aux N A hN0 hA (j ^ 4) (Finset.Icc 1 N) (subset_refl _)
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
  have hqδ : (j : ℝ) ^ 2 / 2 ≤ ((j ^ 4 : ℕ) : ℝ) * ((A.card : ℝ) / (2 * N)) := by
    have e : ((j ^ 4 : ℕ) : ℝ) * ((A.card : ℝ) / (2 * N)) = (j : ℝ) ^ 4 * A.card / (2 * N) := by
      push_cast
      ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hmassR.le (sq_nonneg (j : ℝ))]
  have h2e : (2 : ℝ) ^ j ≤ Real.exp j := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 j
    have h3 : Real.exp 1 ^ j = Real.exp ((j : ℝ) * 1) := (Real.exp_nat_mul 1 j).symm
    rw [h3, mul_one] at h2
    exact h2
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < j ^ 4, x + N ∉ A.image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < j ^ 4, x + N ∉ A.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ (j ^ 4) := hR
      _ ≤ N * Real.exp (-((A.card : ℝ) / (2 * N))) ^ (j ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle _) hNR.le
      _ = N * Real.exp (((j ^ 4 : ℕ) : ℝ) * (-((A.card : ℝ) / (2 * N)))) := by
          rw [Real.exp_nat_mul]
      _ ≤ N * Real.exp (-((j : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hNR.le
      _ ≤ Real.exp j * Real.exp (-((j : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (by rw [hpow]; exact h2e) (Real.exp_pos _).le
      _ = Real.exp ((j : ℝ) - (j : ℝ) ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i < j ^ 4, x + N ∉ A.image (fun b => s i + b))) = ∅ := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i < j ^ 4, x + N ∉ A.image (fun b => s i + b))).card < 1 := by
      exact_mod_cast hsmall
    exact Finset.card_eq_zero.mp (by omega)
  have hcov : ∀ x ∈ Finset.Icc 1 N, ∃ i, i < j ^ 4 ∧ x + N ∈ A.image (fun b => s i + b) := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ i < j ^ 4, x + N ∉ A.image (fun b => s i + b)) :=
      Finset.mem_filter.mpr ⟨hx, hcon⟩
    rw [hzero] at hmem
    simp at hmem
  refine ⟨fun i => s i.val, fun x => if h : ∃ i, i < j ^ 4 ∧ x + N ∈ A.image (fun b => s i + b)
      then ⟨h.choose, h.choose_spec.1⟩ else ⟨0, Nat.pow_pos (by omega)⟩, fun x hx => ?_⟩
  have h := hcov x hx
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h.choose_spec.2
  refine ⟨b, hb, ?_⟩
  simp only [dif_pos h]
  omega
