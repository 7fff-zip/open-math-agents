import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2
import Mathlib

/-!
# Olivier's theorem for monotone summable sequences

Step H2 of reduction R13.H3.R2 of Erdős 142 (reduction by @bennybuoy): a nonnegative antitone
summable real sequence f satisfies n f_n → 0. This is Olivier's theorem (1827), a classical
result formalized here.

Proof. The partial sums S_n are within ε/4 of the sum for n ≥ N. For j ≥ 2N, monotonicity
gives (j - ⌊j/2⌋) f_j ≤ S_j - S_⌊j/2⌋ < ε/2, and j ≤ 2 (j - ⌊j/2⌋).
-/

namespace OMAOlivier

/-- Olivier's theorem: a nonnegative antitone summable sequence satisfies n f_n → 0. -/
theorem olivier (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (ha : Antitone f) (hsum : Summable f) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * f n) Filter.atTop (nhds 0) := by
  have ht := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (ε / 4) (by linarith)
  refine ⟨2 * N, fun j hj => ?_⟩
  have hm : N ≤ j / 2 := by omega
  have hjN : N ≤ j := by omega
  have h1 := hN (j / 2) hm
  have h2 := hN j hjN
  rw [Real.dist_eq] at h1 h2 ⊢
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have hIco : ∑ i ∈ Finset.Ico (j / 2) j, f i
      = ∑ i ∈ Finset.range j, f i - ∑ i ∈ Finset.range (j / 2), f i :=
    Finset.sum_Ico_eq_sub _ (Nat.div_le_self j 2)
  have hlow : ((j - j / 2 : ℕ) : ℝ) * f j ≤ ∑ i ∈ Finset.Ico (j / 2) j, f i := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico (j / 2) j) f (f j)
      (fun i hi => ha (le_of_lt (Finset.mem_Ico.mp hi).2))
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  have hhalf : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    have h : j ≤ 2 * (j - j / 2) := by omega
    exact_mod_cast h
  have hu := h0 j
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hprod : (j : ℝ) * f j ≤ 2 * ((j - j / 2 : ℕ) : ℝ) * f j :=
    mul_le_mul_of_nonneg_right hhalf hu
  rw [sub_zero, abs_of_nonneg (mul_nonneg hj0 hu)]
  linarith

end OMAOlivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H2 :=
  fun f h0 ha hs => OMAOlivier.olivier f h0 ha hs
