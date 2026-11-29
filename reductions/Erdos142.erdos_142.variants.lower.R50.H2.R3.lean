import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3

open Erdos142 Filter Real

-- Cover the interval by integer translates of an extremal set, assigning each
-- point to its first covering translate. Random translates from the difference
-- interval give the logarithmic covering cost by a union bound.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ q : ℕ, (q : ℝ) * r k N ≤ 4 * N * log N ∧
      ∃ f : ℕ → Fin q, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
        ¬ ∀ i < k, f (a + i * d) = f a

-- A quantitative multicolor van der Waerden estimate on the interval.
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 4 = 2 ∨ k % 4 = 3 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ (log N) ^ 4 → ∀ f : ℕ → Fin q,
      ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧
        ∀ i < k, f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H2 := by
  intro hcover hmono
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcover k hk, hmono k hk hres,
    hlog.eventually (eventually_ge_atTop (4 : ℝ))] with N hc hm hL
  change 4 ≤ log (N : ℝ) at hL
  obtain ⟨q, hcost, f, hf⟩ := hc
  have hq : (log (N : ℝ)) ^ 4 ≤ q := by
    by_contra! h
    obtain ⟨a, d, ha, hd, hend, hi⟩ := hm q h.le f
    exact hf a d ha hd hend hi
  have hpos : 0 < log (N : ℝ) := by linarith
  have hscale : 4 * log (N : ℝ) ≤ log (N : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hpos.le]
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hpos) : _)
  calc
    (r k N : ℝ) * log N ^ 2 * log N ^ 2 = log N ^ 4 * r k N := by ring
    _ ≤ q * (r k N : ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ 4 * N * log N := hcost
    _ ≤ N * log N ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3
