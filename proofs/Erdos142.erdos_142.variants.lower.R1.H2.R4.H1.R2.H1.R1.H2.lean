import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R2.H1.R1
-- Credit: @futurum-dev

/-! Greedy covering by translates. Among 2N shifts some shift covers at least a |S| / (2N) fraction of the
points not yet covered, so after q shifts at most N (1 - |S| / (2N))^q <= N exp(-q |S| / (2N)) < 1 points of
[1, N] are uncovered, i.e. none. -/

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


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1.H2 := by
  intro N q S hN0 _ hS hmass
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
  have hlog : Real.log (N : ℝ) < (q : ℝ) * ((S.card : ℝ) / (2 * N)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
    linarith
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter
          (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card : ℝ)
        ≤ N * (1 - (S.card : ℝ) / (2 * N)) ^ q := hR
      _ ≤ N * Real.exp (-((S.card : ℝ) / (2 * N))) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδle q) hNR.le
      _ = Real.exp (Real.log (N : ℝ) + (q : ℝ) * (-((S.card : ℝ) / (2 * N)))) := by
          rw [Real.exp_add, Real.exp_log hNR, Real.exp_nat_mul]
      _ < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.2 (by linarith)
  have hempty : (Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b)) = ∅ := by
    rw [← Finset.card_eq_zero]
    have : ((Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b))).card < 1 := by exact_mod_cast hsmall
    omega
  refine ⟨fun t => s t.val, fun x hx => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : x ∈ (Finset.Icc 1 N).filter
      (fun x => ∀ i < q, x + N ∉ S.image (fun b => s i + b)) := by
    refine Finset.mem_filter.2 ⟨hx, fun i hi hin => ?_⟩
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hin
    exact hcon ⟨i, hi⟩ b hb e.symm
  rw [hempty] at hmem
  exact absurd hmem (Finset.notMem_empty x)
