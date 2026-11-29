import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32

/-!
One witness length at each dyadic density gives a bound at every sufficiently
large length by interval covering. Choosing the density exponent before the
progression length gives the same logarithmic saving for every eligible length.
The interpolation follows variants.lower.R1.H2.R14.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1

open Erdos142 Filter Real

/-- Covering a long interval by blocks of length M transfers an upper bound
on the extremal density at M to every larger scale, within a factor of two. -/
def H1 : Prop :=
  ∀ k M N : ℕ, M ≤ N → r k N * M ≤ 2 * (r k M * N)

/-- At each sufficiently small dyadic density, one interval length suffices.
The exponent c is common to all eligible progression lengths. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ i : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ log (M : ℝ) ^ c ≤ (2 : ℝ) ^ i ∧ 2 ^ i * r k M ≤ M

/-- Interpolate from the witness at density 2⁻ⁱ to a length whose
logarithm to the power c lies between successive powers of two. -/
lemma saving_of_witness {k : ℕ} {c : ℝ} (hc : 1 < c) (hDens : H1) {i N N' : ℕ}
    (hN : 0 < N) (hlogN : log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i) (hrN : 2 ^ i * r k N ≤ N)
    (hN' : 0 < N') (hx1 : 1 ≤ log (N' : ℝ)) (hx4 : 4 ≤ log (N' : ℝ) ^ ((c - 1) / 2))
    (hlow : (2 : ℝ) ^ i ≤ log (N' : ℝ) ^ c) (hupp : log (N' : ℝ) ^ c < (2 : ℝ) ^ (i + 1)) :
    (r k N' : ℝ) ≤ (N' : ℝ) / log (N' : ℝ) ^ (1 + (c - 1) / 2) := by
  have hxpos : 0 < log (N' : ℝ) := by linarith
  have hNN' : N ≤ N' := by
    have h1 : log (N : ℝ) ≤ log (N' : ℝ) :=
      (Real.rpow_le_rpow_iff (Real.log_natCast_nonneg N) hxpos.le (by linarith)).mp
        (hlogN.trans hlow)
    have h2 : (N : ℝ) ≤ (N' : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast hN) (by exact_mod_cast hN')).mp h1
    exact_mod_cast h2
  have hnat : r k N' * 2 ^ i ≤ 2 * N' := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc r k N' * 2 ^ i * N = 2 ^ i * (r k N' * N) := by ring
      _ ≤ 2 ^ i * (2 * (r k N * N')) := Nat.mul_le_mul_left _ (hDens k N N' hNN')
      _ = 2 * N' * (2 ^ i * r k N) := by ring
      _ ≤ 2 * N' * N := Nat.mul_le_mul_left _ hrN
  have hreal : (r k N' : ℝ) * (2 : ℝ) ^ i ≤ 2 * (N' : ℝ) := by exact_mod_cast hnat
  have hP : 0 < log (N' : ℝ) ^ (1 + (c - 1) / 2) := Real.rpow_pos_of_pos hxpos _
  have hsplit : log (N' : ℝ) ^ c =
      log (N' : ℝ) ^ (1 + (c - 1) / 2) * log (N' : ℝ) ^ ((c - 1) / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have h4P : 4 * log (N' : ℝ) ^ (1 + (c - 1) / 2) ≤ 2 * (2 : ℝ) ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hx4 hP.le
    rw [pow_succ] at hupp
    linarith
  have hr0 : (0 : ℝ) ≤ (r k N' : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hP]
  nlinarith [mul_le_mul_of_nonneg_left h4P hr0]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32.H2 := by
  rintro hDens ⟨c, hc, hWit⟩
  refine ⟨(c - 1) / 2, by linarith, ?_⟩
  intro k hk hfive
  have hev := hWit k hk hfive
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp hev
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPowε : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ ((c - 1) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (c - 1) / 2)).comp hLog
  have hPowc : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < c)).comp hLog
  filter_upwards [eventually_gt_atTop 0, hLog.eventually_ge_atTop 1,
    hPowε.eventually_ge_atTop 4, hPowc.eventually_ge_atTop ((2 : ℝ) ^ i0)]
    with N' hN' hx1 hx4 hxi0
  obtain ⟨i, hlow, hupp⟩ :=
    exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : 0 ≤ c)) (one_lt_two (α := ℝ))
  have hi : i0 ≤ i := by
    have hlt : i0 < i + 1 :=
      (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hxi0.trans_lt hupp)
    omega
  obtain ⟨N, hN, hlogN, hrN⟩ := hi0 i hi
  exact saving_of_witness hc hDens hN hlogN hrN hN' hx1 hx4 hlow hupp

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1
