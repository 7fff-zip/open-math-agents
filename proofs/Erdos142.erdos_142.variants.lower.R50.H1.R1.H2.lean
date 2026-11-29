import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1

/-!
# Erdos142 lower R50.H1.R1.H2: covering an interval by random translates

Put `K = N + M` and `s = |S|` (so `s ≤ N < K`). For a test point `x ∈ [1, M]`, the shifts
`σ < K` with `x + N - σ ∈ S` form the set `G x = {x + N - b : b ∈ S}`, which lies in `[0, K)`
and has exactly `s` elements. Count tuples `σ : Fin q → [0, K)`: there are `K ^ q` of them, and
those that miss `x` (no coordinate in `G x`) number `(K - s) ^ q`. If every tuple missed some
`x ∈ [1, M]`, then `K ^ q ≤ M * (K - s) ^ q`. But
`((K - s) / K) ^ q ≤ exp (-(s / K)) ^ q = exp (-(q s / K)) < exp (-log M) = 1 / M`,
using `1 - a ≤ exp (-a)` and the budget `K log M < q s`; so `M * (K - s) ^ q < K ^ q`.
Hence some tuple hits every test point, and `σ t = x + N - b` gives `x + N = σ t + b`.
-/

namespace OMAProof.E142R50H1R1H2

open Finset Real

/-- The analytic estimate `M * (K - s) ^ q < K ^ q`. -/
lemma key (M K q s : ℕ) (hM : 0 < M) (hsK : s ≤ K) (hK : 0 < K)
    (hlog : (K : ℝ) * log (M : ℝ) < (q : ℝ) * s) :
    (M : ℝ) * ((K : ℝ) - s) ^ q < (K : ℝ) ^ q := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsKr : (s : ℝ) ≤ K := by exact_mod_cast hsK
  have he : ((K : ℝ) - s) / K = 1 - s / K := by field_simp
  have h0 : 0 ≤ ((K : ℝ) - s) / K := div_nonneg (by linarith) hKr.le
  have h1 : ((K : ℝ) - s) / K ≤ exp (-((s : ℝ) / K)) := by
    rw [he]
    have := Real.add_one_le_exp (-((s : ℝ) / K))
    linarith
  have h2 : (((K : ℝ) - s) / K) ^ q ≤ exp (-((s : ℝ) / K)) ^ q := pow_le_pow_left₀ h0 h1 q
  rw [← Real.exp_nat_mul] at h2
  have h3 : log (M : ℝ) < (q : ℝ) * s / K := by
    rw [lt_div_iff₀ hKr]
    linarith
  have h4 : (q : ℝ) * -((s : ℝ) / K) < -log (M : ℝ) := by
    have : (q : ℝ) * -((s : ℝ) / K) = -((q : ℝ) * s / K) := by ring
    rw [this]
    linarith
  have h5 : exp ((q : ℝ) * -((s : ℝ) / K)) < (M : ℝ)⁻¹ := by
    calc exp ((q : ℝ) * -((s : ℝ) / K)) < exp (-log (M : ℝ)) := Real.exp_lt_exp.2 h4
      _ = (M : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hMr]
  have h6 : (((K : ℝ) - s) / K) ^ q < (M : ℝ)⁻¹ := lt_of_le_of_lt h2 h5
  rw [div_pow, div_lt_iff₀ (by positivity)] at h6
  calc (M : ℝ) * ((K : ℝ) - s) ^ q < (M : ℝ) * ((M : ℝ)⁻¹ * (K : ℝ) ^ q) :=
        mul_lt_mul_of_pos_left h6 hMr
    _ = (K : ℝ) ^ q := by field_simp

end OMAProof.E142R50H1R1H2

open OMAProof.E142R50H1R1H2 in
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1.H2 := by
  intro M N q S hM hN hq hS hlog
  set K := N + M with hKdef
  have hsN : S.card ≤ N := by
    have := Finset.card_le_card hS
    simpa using this
  have hsK : S.card ≤ K := by omega
  -- shifts that hit `x`
  let G : ℕ → Finset ℕ := fun x => S.image (fun b => x + N - b)
  have hGsub : ∀ x ∈ Icc 1 M, G x ⊆ range K := by
    intro x hx y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have h1 := Finset.mem_Icc.1 (hS hb)
    have h2 := Finset.mem_Icc.1 hx
    rw [Finset.mem_range]
    omega
  have hGcard : ∀ x, (G x).card = S.card := by
    intro x
    refine Finset.card_image_of_injOn ?_
    intro b1 hb1 b2 hb2 hbb
    have h1 := Finset.mem_Icc.1 (hS hb1)
    have h2 := Finset.mem_Icc.1 (hS hb2)
    simp only at hbb
    omega
  let Ω : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => range K
  let Miss : ℕ → Finset (Fin q → ℕ) := fun x => Fintype.piFinset fun _ => range K \ G x
  have hMiss : ∀ x ∈ Icc 1 M, (Miss x).card = (K - S.card) ^ q := by
    intro x hx
    simp only [Miss]
    rw [Fintype.card_piFinset_const, Finset.card_sdiff_of_subset (hGsub x hx), Finset.card_range,
      hGcard]
  have hex : ∃ σ ∈ Ω, ∀ x ∈ Icc 1 M, σ ∉ Miss x := by
    by_contra hcon
    push Not at hcon
    have hsub : Ω ⊆ (Icc 1 M).biUnion Miss := by
      intro σ hσ
      obtain ⟨x, hx, hm⟩ := hcon σ hσ
      exact Finset.mem_biUnion.2 ⟨x, hx, hm⟩
    have hle : Ω.card ≤ M * (K - S.card) ^ q := by
      calc Ω.card ≤ ((Icc 1 M).biUnion Miss).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ Icc 1 M, (Miss x).card := Finset.card_biUnion_le
        _ = ∑ x ∈ Icc 1 M, (K - S.card) ^ q := Finset.sum_congr rfl hMiss
        _ = M * (K - S.card) ^ q := by simp
    have hΩ : Ω.card = K ^ q := by simp [Ω]
    rw [hΩ] at hle
    have hR : ((K ^ q : ℕ) : ℝ) ≤ ((M * (K - S.card) ^ q : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast [Nat.cast_sub hsK] at hR
    have hlog' : (K : ℝ) * Real.log (M : ℝ) < (q : ℝ) * S.card := by
      rw [hKdef]
      push_cast
      exact hlog
    have := key M K q S.card hM hsK (by omega) hlog'
    linarith
  obtain ⟨σ, hσΩ, hσ⟩ := hex
  refine ⟨σ, fun x hx => ?_⟩
  have hmiss := hσ x hx
  simp only [Miss, Fintype.mem_piFinset] at hmiss
  push Not at hmiss
  obtain ⟨t, ht⟩ := hmiss
  have hr : σ t ∈ range K := (Fintype.mem_piFinset.1 hσΩ) t
  have hg : σ t ∈ G x := by
    by_contra hng
    exact ht (Finset.mem_sdiff.2 ⟨hr, hng⟩)
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hg
  refine ⟨t, b, hb, ?_⟩
  have h1 := Finset.mem_Icc.1 (hS hb)
  omega
