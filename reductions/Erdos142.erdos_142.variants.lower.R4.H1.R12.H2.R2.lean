import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12

/-! A finite density threshold gives a counting bound with exponent two. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2

open Filter Real

/-- A finite density threshold for forcing a progression. The logarithm of the
required interval length is polynomial in the logarithm of the inverse density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      C * (1 + log (1 / δ)) ^ D < log (N : ℝ) →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

/-- Every fixed polynomial in the iterated logarithm grows more slowly
than the first logarithm, here evaluated at inverse density squared-log. -/
def H2 : Prop :=
  ∀ (C : ℝ) (D : ℕ), ∀ᶠ N : ℕ in atTop,
    C * (1 + log (log (N : ℝ) ^ 2)) ^ D < log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H2 := by
  intro hfinite hgrowth k hk A hfree
  obtain ⟨C, hC, D, hprogression⟩ := hfinite k hk
  refine ⟨1, zero_lt_one, ?_⟩
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hgrowth C D, hlog.eventually_ge_atTop 1] with N hscale hL
  have hsq : 1 ≤ log (N : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < log (N : ℝ) ^ 2 := by linarith
  have hexp : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  by_contra! hdense
  apply hfree
  obtain ⟨a, d, hd, hall⟩ := hprogression N (1 / log (N : ℝ) ^ 2)
    (one_div_pos.mpr hpos) ((div_le_one hpos).mpr hsq) (by simpa using hscale)
    (A ∩ Set.Icc 1 N) Set.inter_subset_right (by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hdense.le)
  exact ⟨a, d, hd, fun i hi ↦ (hall i hi).1⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2
