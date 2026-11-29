import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

/-! Translation averaging lets one choose the shape of a finite test set for
each inverse density t. If its largest element is at most exp (t ^ a), choosing
t = (log N) ^ (1 / a) fits the test set into the interval and bounds r k N by
2N / t. The strict inequality a < 1 absorbs the factor two.

Conversely, a bound with logarithmic exponent p > 1 predicts such test sets:
choose 1 / p < a < 1 and take the full interval through the integer part of
exp (t ^ a). Its logarithm is asymptotic to t ^ a, so its p-th power eventually
exceeds t. The construction hypothesis also allows smaller, irregular sets. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1

open Erdos142 Filter Real

/-- Count pairs from an extremal progression-free set and B by their integer
difference. There are at most 2N differences, and the B-coordinates in each
fiber form a translate of a progression-free set. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (B : Finset ℕ), 3 ≤ k → B ⊆ Finset.Icc 1 N →
    r k N * B.card ≤ (2 * N) * B.maxAPFreeCard k

/-- At each sufficiently large inverse density t, find one finite set B in
which every progression-free subset occupies at most a 1/t fraction.
The cost of the construction is measured by the largest element of B. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ exp (t ^ a)) ∧
      t * (B.maxAPFreeCard k : ℝ) ≤ (B.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro average construct k hk
  obtain ⟨a, ha, ha1, hosts⟩ := construct k hk
  let ε : ℝ := (a⁻¹ - 1) / 2
  have hinv : 1 < a⁻¹ := one_lt_inv_iff₀.mpr ⟨ha, ha1⟩
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsplit : 1 + ε + ε = a⁻¹ := by dsimp [ε]; ring
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (inv_pos.mpr ha)).comp hlog
  have habsorb := (tendsto_rpow_atTop hε).comp hlog
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ht.eventually hosts, habsorb.eventually_ge_atTop 2,
    eventually_gt_atTop (1 : ℕ)] with N hhost hfactor hN
  let L := log (N : ℝ)
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < L := log_pos hN'
  change 2 ≤ L ^ ε at hfactor
  obtain ⟨B, hB, hwidth, hsize⟩ := hhost
  change L ^ a⁻¹ * (B.maxAPFreeCard k : ℝ) ≤ (B.card : ℝ) at hsize
  have hfit : exp ((L ^ a⁻¹) ^ a) = (N : ℝ) := by
    rw [← rpow_mul hL.le, inv_mul_cancel₀ ha.ne', rpow_one, exp_log (by positivity : (0 : ℝ) < N)]
  have hsub : B ⊆ Finset.Icc 1 N := by
    intro b hb
    obtain ⟨hb1, hbN⟩ := hwidth b hb
    change (b : ℝ) ≤ exp ((L ^ a⁻¹) ^ a) at hbN
    rw [hfit] at hbN
    exact Finset.mem_Icc.mpr ⟨hb1, by exact_mod_cast hbN⟩
  have hcount : (r k N : ℝ) * B.card ≤ (2 * (N : ℝ)) * B.maxAPFreeCard k := by
    exact_mod_cast average k N B hk hsub
  have hcancel : (r k N : ℝ) * L ^ a⁻¹ ≤ 2 * N := by
    apply le_of_mul_le_mul_right (a := (B.card : ℝ))
    · calc
        (r k N : ℝ) * L ^ a⁻¹ * B.card = ((r k N : ℝ) * B.card) * L ^ a⁻¹ := by ring
        _ ≤ (2 * (N : ℝ) * B.maxAPFreeCard k) * L ^ a⁻¹ :=
          mul_le_mul_of_nonneg_right hcount (rpow_nonneg hL.le _)
        _ = (2 * (N : ℝ)) * (L ^ a⁻¹ * B.maxAPFreeCard k) := by ring
        _ ≤ (2 * (N : ℝ)) * B.card := mul_le_mul_of_nonneg_left hsize (by positivity)
    · exact_mod_cast Finset.card_pos.mpr hB
  change (r k N : ℝ) ≤ (N : ℝ) / L ^ (1 + ε)
  rw [le_div_iff₀ (rpow_pos_of_pos hL _)]
  have hprod : L ^ (1 + ε) * L ^ ε = L ^ a⁻¹ := by rw [← rpow_add hL, hsplit]
  have hfinal : ((r k N : ℝ) * L ^ (1 + ε)) * 2 ≤ 2 * N := calc
    _ ≤ ((r k N : ℝ) * L ^ (1 + ε)) * L ^ ε :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (r k N : ℝ) * L ^ a⁻¹ := by rw [mul_assoc, hprod]
    _ ≤ _ := hcancel
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1
