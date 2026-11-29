import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41

/-! Transfer a weighted reciprocal-sum bound to interval densities by averaging
translated copies of an extremal set against a nonnegative weight. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3

open Erdos142 Filter Real Finset

/-- A logarithmic moment of the reciprocal sum is bounded uniformly over
finite progression-free sets, with the bound allowed to depend on the length. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 11 ≤ k → ∃ C : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, (log (n : ℝ)) ^ δ / n ≤ C

/-- Some translate of an extremal set, clipped to the interval, captures at
least its density times half the total weight. There are fewer than twice
the interval length many relevant shifts. -/
def H2 : Prop :=
  ∀ k N : ℕ, 11 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Icc 1 N, w n) ≤ (2 * N : ℝ) * ∑ n ∈ A, w n

/-- Lower integral estimate for the logarithmically weighted harmonic sum. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * log (N : ℝ) ^ (1 + δ) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ^ δ / n

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H2 := by
  rintro ⟨δ, hδ, hmoment⟩ havg hsum
  have hd : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hd, ?_⟩
  intro k hk
  obtain ⟨C, hC⟩ := hmoment k hk
  obtain ⟨c, hc, hlower⟩ := hsum δ hδ
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrowth := (tendsto_rpow_atTop hd).comp hlog
  filter_upwards [hlower, eventually_gt_atTop (1 : ℕ),
    hgrowth.eventually (eventually_ge_atTop (2 * C / c))] with N hN hlarge hfactor
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hlarge)
  let w := fun n : ℕ => log (n : ℝ) ^ δ / n
  have hw (n : ℕ) : 0 ≤ w n := by
    cases n with
    | zero => simp [w]
    | succ m =>
      have h : 0 ≤ log ((m + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.le_add_left 1 m)
      exact div_nonneg (rpow_nonneg h _) (by positivity)
  obtain ⟨A, _, hfree, ha⟩ := havg k N hk (by omega) w hw
  have hmajor : (r k N : ℝ) * (c * log (N : ℝ) ^ (1 + δ)) ≤ (2 * N : ℝ) * C :=
    (mul_le_mul_of_nonneg_left hN (by positivity)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (hC A hfree) (by positivity)))
  change 2 * C / c ≤ log (N : ℝ) ^ (δ / 2) at hfactor
  have hscale := (div_le_iff₀ hc).mp hfactor
  have hsplit : 1 + δ = (1 + δ / 2) + δ / 2 := by ring
  rw [hsplit, rpow_add hlogN] at hmajor
  apply (le_div_iff₀ (rpow_pos_of_pos hlogN _)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < c * log (N : ℝ) ^ (δ / 2) by positivity)
  calc
    _ = (r k N : ℝ) * (c * (log (N : ℝ) ^ (1 + δ / 2) * log (N : ℝ) ^ (δ / 2))) := by ring
    _ ≤ (2 * N : ℝ) * C := hmajor
    _ = (N : ℝ) * (2 * C) := by ring
    _ ≤ _ := by simpa [mul_comm c] using mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg N)

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3
