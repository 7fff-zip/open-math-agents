import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. One step: for U in [1, N] some shift s in [0, 2N) covers at least
|U| |S| / (2N) points of U (double counting). With N = 4^j <= t |S| and q = 4 t (j + 1) shifts at most
N e^(-2(j+1)) < 1 points are uncovered; colour x by a covering index, the shift used is 2N - s. -/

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1.H1 := by
  intro j t S hS hmass
  classical
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 4 ^ j := ⟨_, rfl⟩
  rw [← hNdef] at hS hmass ⊢
  have hNj : (N : ℝ) ≤ (4 : ℝ) ^ j := by
    rw [hNdef]
    push_cast
    exact le_refl _
  have hN0 : 0 < N := by rw [hNdef]; exact Nat.pow_pos (by norm_num)
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = 4 * t * (j + 1) := ⟨_, rfl⟩
  rw [← hqdef]
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at hmass
      omega
    · exact h
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hmassN : 4 * N * (j + 1) ≤ q * S.card := by
    rw [hqdef]
    calc 4 * N * (j + 1) ≤ 4 * (t * S.card) * (j + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmass)
      _ = 4 * t * (j + 1) * S.card := by ring
  have hmassR : 4 * (N : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) * S.card := by exact_mod_cast hmassN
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
  have hqδ : ((j + 1 : ℕ) : ℝ) * 2 ≤ q * ((S.card : ℝ) / (2 * N)) := by
    have e : (q : ℝ) * ((S.card : ℝ) / (2 * N)) = (q : ℝ) * S.card / (2 * N) := by ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith
  have he2 : Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : (4 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h3
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (S.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((S.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle q) hNR.le
      _ = N * Real.exp (q * (-((S.card : ℝ) / (2 * N)))) := by rw [Real.exp_nat_mul]
      _ ≤ N * Real.exp (((j + 1 : ℕ) : ℝ) * (-2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hNR.le
      _ = N * Real.exp (-2) ^ (j + 1) := by rw [Real.exp_nat_mul]
      _ ≤ (4 : ℝ) ^ j * (1 / 4) ^ (j + 1) :=
          mul_le_mul hNj (pow_le_pow_left₀ (Real.exp_pos _).le he2 _)
            (by positivity) (by positivity)
      _ = 1 / 4 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]
          norm_num
      _ < 1 := by norm_num
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))) = ∅ := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card < 1 := by
      exact_mod_cast hsmall
    exact Finset.card_eq_zero.mp (by omega)
  have hcov : ∀ x ∈ Finset.Icc 1 N, ∃ i, i < q ∧ x + N ∈ S.image (fun b => s i + b) := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hmem : x ∈ (Finset.Icc 1 N).filter
        (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b)) :=
      Finset.mem_filter.mpr ⟨hx, hcon⟩
    rw [hzero] at hmem
    simp at hmem
  refine ⟨fun i => 2 * N - s i.val, fun x => if h : ∃ i, i < q ∧ x + N ∈ S.image (fun b => s i + b)
      then ⟨h.choose, h.choose_spec.1⟩ else ⟨0, hq0⟩, fun x hx => ?_⟩
  have h := hcov x hx
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h.choose_spec.2
  have hx' := Finset.mem_Icc.mp hx
  refine ⟨b, hb, ?_⟩
  simp only [dif_pos h]
  omega
