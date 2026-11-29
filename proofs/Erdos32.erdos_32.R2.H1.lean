import OMAReductions.R_Erdos32_erdos_32_R2

-- Credit: @Oceanswave
/-! Dyadic-shell logarithmic counting transport (`Erdos32.erdos_32.R2.H1`). -/

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2.H1 := by
  intro B hBsub hBo
  apply IsLittleO.of_bound
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε' : ℝ := ε * (Real.log 2) ^ 2
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hBo.bound hε')
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ K))] with N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNK : 2 ^ K ≤ N := (le_max_right _ _).trans hN
  let k : ℕ := Nat.log 2 N
  have hkK : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hNK
  let A : Set ℕ := {0} ∪ ⋃ j : ℕ, (B j : Set ℕ)
  have hfilt_sub : (Finset.Icc 1 N).filter (· ∈ A) ⊆ (Finset.range (k + 1)).biUnion B := by
    intro a ha
    obtain ⟨haIcc, haA⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp haIcc
    rcases haA with h0 | hU
    · simp only [Set.mem_singleton_iff] at h0; omega
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
      have hjlo : 2 ^ j ≤ a := (Finset.mem_Ico.mp (hBsub j hj)).1
      have hNhi : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have hlt : 2 ^ j < 2 ^ (k + 1) := by omega
      have hjk : j < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, hj⟩
  have hcard_le : ((Finset.Icc 1 N).filter (· ∈ A)).card ≤ ∑ j ∈ Finset.range (k + 1), (B j).card :=
    (Finset.card_le_card hfilt_sub).trans Finset.card_biUnion_le
  have hkbound := hK k hkK
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hkbound
  have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hklog : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) h2k_le
    simpa [Real.log_pow] using h1
  have hksq : (k : ℝ) ^ 2 * (Real.log 2) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    have hnonneg : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
    have hsq := mul_le_mul hklog hklog hnonneg (hnonneg.trans hklog)
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  calc (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)
      ≤ ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ε' * (k : ℝ) ^ 2 := hkbound
    _ = ε * ((k : ℝ) ^ 2 * (Real.log 2) ^ 2) := by dsimp only [ε']; ring
    _ ≤ ε * (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hksq hε.le
