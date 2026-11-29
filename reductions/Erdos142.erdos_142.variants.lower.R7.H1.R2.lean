import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7

/-!
For every dyadic length in a window of exponents from m to 2m, interval
partitioning gives a lower bound for the dyadic density in terms of the
density at N. The window contains m indices, each of weight at least m.
Taking m to be the integer part of half the logarithm of N recovers the
square of the logarithm from a tail of the convergent series.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2

open Erdos142 Filter Real Asymptotics
open scoped Topology BigOperators

/-- The dyadic extremal densities have finite first moment. Theorem 1.1 of
Quasipolynomial Bounds for Arithmetic Progressions gives a majorant of
the form C j exp (-c j^δ), with δ positive. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Summable (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j))

/-- Partitioning an interval into blocks of length M costs at most a factor
of two in density, since the final block may be shorter than M. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    (r k N : ℝ) / (2 * N) ≤ (r k M : ℝ) / M

lemma window_small {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (2 * m), f j) atTop (𝓝 0) := by
  have hs := hf.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m)) tendsto_id
  have h := (hs.comp hd).sub hs
  rw [sub_self] at h
  refine h.congr fun m => ?_
  rw [Finset.sum_Ico_eq_sub _ (by omega : m ≤ 2 * m)]
  rfl

lemma window_lower (hblock : H2) {k N m : ℕ} (hk : 3 ≤ k)
    (hscale : 2 ^ (2 * m) ≤ N) :
    (m : ℝ) ^ 2 * ((r k N : ℝ) / (2 * N)) ≤
      ∑ j ∈ Finset.Ico m (2 * m), (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  let d : ℝ := (r k N : ℝ) / (2 * N)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  calc
    (m : ℝ) ^ 2 * d = ∑ _j ∈ Finset.Ico m (2 * m), (m : ℝ) * d := by
      simp [two_mul, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hmj, hjm⟩ := Finset.mem_Ico.mp hj
      have hsize : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hjm.le).trans hscale
      have hden := hblock k (2 ^ j) N hk (by positivity) hsize
      push_cast at hden
      exact mul_le_mul (Nat.cast_le.mpr hmj) hden hd (Nat.cast_nonneg _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7.H1 := by
  intro hmoment hblock k hk
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have htail := window_small (hmoment k hk)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_order.mp htail).2 (ε / 32) (by positivity))
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * (T : ℝ) + 4), eventually_gt_atTop 0]
    with N hL hN
  let L := log (N : ℝ)
  let m := ⌊L / 2⌋₊
  change 2 * (T : ℝ) + 4 ≤ L at hL
  have hLpos : 0 < L := by linarith [show 0 ≤ (T : ℝ) by positivity]
  have hm : (m : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
  have hm' : L / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmT : T ≤ m := Nat.le_floor (by linarith : (T : ℝ) ≤ L / 2)
  have hLm : L ≤ 4 * (m : ℝ) := by linarith [show 0 ≤ (T : ℝ) by positivity]
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hscale : 2 ^ (2 * m) ≤ N := by
    have hlogpow : log ((2 : ℝ) ^ (2 * m)) ≤ log (N : ℝ) := by
      rw [Real.log_pow]
      push_cast
      calc
        2 * (m : ℝ) * log 2 ≤ 2 * (m : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]) (by positivity)
        _ ≤ L := by linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) hNp).mp hlogpow
  have hwin := (window_lower hblock hk hscale).trans_lt (hT m hmT)
  have hmass : (m : ℝ) ^ 2 * r k N < ε / 32 * (2 * N) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hwin
    exact hwin
  have hsquare : L ^ 2 ≤ 16 * (m : ℝ) ^ 2 := by
    nlinarith [sq_le_sq' (by linarith : -(4 * (m : ℝ)) ≤ L) hLm]
  change ‖(r k N : ℝ)‖ ≤ ε * ‖(N : ℝ) / L ^ (2 : ℝ)‖
  rw [Real.rpow_two, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hNp.le (sq_nonneg _)), ← mul_div_assoc,
    le_div_iff₀ (sq_pos_of_pos hLpos)]
  change (r k N : ℝ) * L ^ 2 ≤ ε * N
  nlinarith [mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg (r k N))]

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2
