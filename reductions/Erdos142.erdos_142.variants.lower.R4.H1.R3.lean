import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

/-! A translate-covering argument transfers a multicolor van der Waerden estimate
to an upper bound for the size of progression-free subsets of intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3

open Erdos142 Filter Real

/-- Cover the interval by integer translates of a largest progression-free set,
and color each point by the first translate containing it. Averaging over shifts
covers at least a fraction r k N / (2 N) of the remaining points per round. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ q : ℕ, ∃ c : ℕ → Fin q,
      (q : ℝ) * r k N ≤ 4 * N * log N ∧
      ¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧
        ∀ i < k, c (a + i * d) = c a

/-- A quantitative multicolor van der Waerden bound on intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) < (log N) ^ 4 → ∀ c : ℕ → Fin q,
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧
        ∀ i < k, c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro cover ramsey k hk
  refine ⟨1, zero_lt_one, ?_⟩
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cover k hk, ramsey k hk, hlog.eventually_ge_atTop 4] with N hc hw hL
  change 4 ≤ log (N : ℝ) at hL
  obtain ⟨q, c, hsize, hfree⟩ := hc
  have hq : (log (N : ℝ)) ^ 4 ≤ (q : ℝ) :=
    le_of_not_gt fun h => hfree (hw q h c)
  have hprod := (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (r k N))).trans hsize
  have hpos : 0 < log (N : ℝ) := by linarith
  rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    le_div_iff₀ (sq_pos_of_pos hpos)]
  refine le_of_mul_le_mul_right ?_ (show 0 < (log (N : ℝ)) ^ 2 by positivity)
  calc
    (r k N : ℝ) * log N ^ 2 * log N ^ 2 = log N ^ 4 * r k N := by ring
    _ ≤ 4 * N * log N := hprod
    _ ≤ (N : ℝ) * log N ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hpos.le) (sub_nonneg.mpr hL)]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3
