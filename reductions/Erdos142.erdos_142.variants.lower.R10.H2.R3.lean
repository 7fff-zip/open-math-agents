import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3

open Erdos142 Filter Real

/-- A quantitative multicolour van der Waerden bound at odd progression lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ log (N : ℝ) ^ 4 → ∀ c : ℕ → Fin q,
      ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧
        ∀ i < k, c (a + i * d) = c a

/-- Cover the interval by translates of an extremal progression-free set,
then colour each point by the first translate covering it. Averaging over
integer shifts gives a covering cost proportional to the inverse density
times the logarithm of the interval length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (r k N : ℝ) * q ≤ 4 * N * log (N : ℝ) ∧
      ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
        ∃ i < k, c (a + i * d) ≠ c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H2 := by
  intro hRamsey hCover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hOdd
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRamsey k hk hOdd, hCover k hk,
    hLog.eventually (eventually_ge_atTop (4 : ℝ))] with N hMono hColor hLarge
  change 4 ≤ log (N : ℝ) at hLarge
  obtain ⟨q, c, hCost, hAvoid⟩ := hColor
  have hPalette : log (N : ℝ) ^ 4 ≤ (q : ℝ) := by
    by_contra! h
    obtain ⟨a, d, ha, hd, hEnd, hConst⟩ := hMono q h.le c
    obtain ⟨i, hi, hDiff⟩ := hAvoid a d ha hd hEnd
    exact hDiff (hConst i hi)
  have hPos : 0 < log (N : ℝ) := by linarith
  have hBound := (mul_le_mul_of_nonneg_left hPalette
    (Nat.cast_nonneg (r k N) : (0 : ℝ) ≤ r k N)).trans hCost
  have hScale : 4 * (N : ℝ) * log (N : ℝ) ≤ N * log (N : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (mul_nonneg hPos.le (sub_nonneg.mpr hLarge))]
  norm_num [Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos hPos)).2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hPos)
  calc
    (r k N : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) ^ 2 =
        r k N * log (N : ℝ) ^ 4 := by ring
    _ ≤ _ := hBound.trans hScale

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3
