import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

/-! Reconstruct extremal density from its losses along repeated squaring.
Qualitative decay fixes the limit, while the local loss estimate gives a
geometrically summable error since squaring doubles the logarithm. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2

open Erdos142 Filter Real
open scoped Topology

/-- Qualitative Szemerédi density decay at each relevant length. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    Tendsto (fun N : ℕ ↦ (r k N : ℝ) / N) atTop (𝓝 0)

/-- The density lost between a block and a square array of consecutive blocks.
Only the exponent of this local estimate is uniform in the progression length. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / N - (r k (N ^ 2) : ℝ) / (N : ℝ) ^ 2 ≤
        C / (log (N : ℝ)) ^ (1 + ε)

/-- Iterate along N, N², N⁴, ... . If the corrected density increases at each
step, the limiting density bounds it already at the initial scale. -/
lemma square_iteration (f g : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (N : ℕ) (hN : 1 < N) (hg : ∀ M ≥ N, 0 ≤ g M)
    (hstep : ∀ M ≥ N, f M - g M ≤ f (M ^ 2) - g (M ^ 2)) :
    f N ≤ g N := by
  let s (j : ℕ) := N ^ (2 ^ j : ℕ)
  have hs0 : s 0 = N := by simp [s]
  have hs (j : ℕ) : s (j + 1) = s j ^ 2 := by simp only [s, pow_succ 2 j, pow_mul]
  have hlarge (j : ℕ) : N ≤ s j := by
    induction j with
    | zero => simp [hs0]
    | succ j ih => rw [hs]; nlinarith
  have hiter (j : ℕ) : f N - g N ≤ f (s j) - g (s j) := by
    induction j with
    | zero => simp [hs0]
    | succ j ih => rw [hs]; exact ih.trans (hstep _ (hlarge j))
  have htop : Tendsto s atTop atTop := by
    apply StrictMono.tendsto_atTop
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hs]
    have hj := hlarge j
    nlinarith
  have hlim : f N - g N ≤ 0 := by
    apply ge_of_tendsto (hf.comp htop)
    exact Eventually.of_forall fun j ↦ (hiter j).trans (sub_le_self _ (hg _ (hlarge j)))
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H2 := by
  rintro hzero ⟨ε, hε, hloss⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  intro k hk hmod
  obtain ⟨C, hC, hlocal⟩ := hloss k hk hmod
  obtain ⟨B, hB⟩ := eventually_atTop.1 hlocal
  let f (M : ℕ) := (r k M : ℝ) / M
  let g (M : ℕ) := (2 * C) / (log (M : ℝ)) ^ (1 + ε)
  have hlog : Tendsto (fun M : ℕ ↦ log (M : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have habsorb := (tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp hlog
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (1 : ℕ),
    habsorb.eventually (eventually_ge_atTop (2 * C))] with N hNB hN hfactor
  have hbound : f N ≤ g N := by
    apply square_iteration f g (hzero k hk hmod) N hN
    · intro M hM
      have hpos : 0 < log (M : ℝ) := log_pos (by exact_mod_cast hN.trans_le hM)
      dsimp [g]
      positivity
    · intro M hM
      have hpos : 0 < log (M : ℝ) := log_pos (by exact_mod_cast hN.trans_le hM)
      have hd : 0 < log (M : ℝ) ^ (1 + ε) := rpow_pos_of_pos hpos _
      have htwo : (2 : ℝ) ≤ 2 ^ (1 + ε) := by
        calc
          (2 : ℝ) = 2 ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hhalf : g (M ^ 2) ≤ C / log (M : ℝ) ^ (1 + ε) := by
        simp only [g, Nat.cast_pow, log_pow, Nat.cast_ofNat,
          mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le]
        rw [← div_div]
        apply div_le_div_of_nonneg_right _ hd.le
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      have hl : f M - f (M ^ 2) ≤ C / log (M : ℝ) ^ (1 + ε) := by
        simpa only [f, Nat.cast_pow] using hB M (hNB.trans hM)
      change f M - (2 * C) / _ ≤ _
      linarith [show (2 * C) / log (M : ℝ) ^ (1 + ε) =
        2 * (C / log (M : ℝ) ^ (1 + ε)) by ring]
  have hpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hpow : log (N : ℝ) ^ (1 + ε) =
      log (N : ℝ) ^ (1 + ε / 2) * log (N : ℝ) ^ (ε / 2) := by
    rw [← rpow_add hpos]
    congr 1
    ring
  have hgN : g N ≤ 1 / log (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [g]
    rw [hpow, div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (div_le_one (by positivity)).2 hfactor
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr := (div_le_iff₀ hnpos).mp (hbound.trans hgN)
  simpa only [div_eq_inv_mul, mul_one] using hr

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2
