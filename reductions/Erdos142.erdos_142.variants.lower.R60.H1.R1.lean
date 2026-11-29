import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! A block estimate compares the density at length N to every dyadic density
below it. Summing with quadratic weights gains three powers of the logarithm,
one of which absorbs the constant in the moment bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1

open Erdos142 Filter Real

/-- A bounded second moment for the densities at dyadic lengths. The
quasipolynomial estimate of Theorem 1.1 of Quasipolynomial Bounds for
Arithmetic Progressions gives a summable majorant even after this weighting. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ C : ℝ, ∀ t : ℕ, (∑ j ∈ Finset.range t,
      ((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) ≤ C

/-- Partitioning an interval into blocks of length M bounds its extremal
density by twice the extremal density on a block, including the last fragment. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 0 < M → M ≤ N → M * r k N ≤ 2 * N * r k M

lemma cube_le_sum (t : ℕ) :
    (t : ℝ) ^ 3 ≤ 3 * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [sq_nonneg (t : ℝ), Nat.cast_nonneg (α := ℝ) t]

lemma density_moment_bound (hblock : H2) (k N t : ℕ) (hN : 0 < N)
    (hscale : ∀ j < t, 2 ^ j ≤ N) :
    (t : ℝ) ^ 3 * ((r k N : ℝ) / N) ≤
      6 * ∑ j ∈ Finset.range t,
        ((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  let d : ℝ := (r k N : ℝ) / N
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsum := Finset.sum_le_sum (s := Finset.range t) (fun j hj => by
    have h := hblock k (2 ^ j) N (by positivity) (hscale j (Finset.mem_range.mp hj))
    have hreal : (2 : ℝ) ^ j * r k N ≤ 2 * N * r k (2 ^ j) := by exact_mod_cast h
    have hden : d ≤ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
      dsimp [d]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc
      ((j : ℝ) + 1) ^ 2 * d ≤ ((j : ℝ) + 1) ^ 2 * _ :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ = 2 * (((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) := by ring)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcube := mul_le_mul_of_nonneg_right (cube_le_sum t) hd
  change (t : ℝ) ^ 3 * d ≤ _
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H1 := by
  intro hm hblock k hk hres
  obtain ⟨C, hC⟩ := hm k hk hres
  refine ⟨1, zero_lt_one, ?_⟩
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hlog.eventually (eventually_ge_atTop (6 * C))] with N hN hlarge
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  let t := (Nat.log 2 N).succ
  have ht : log (N : ℝ) ≤ (t : ℝ) := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ t := by
      exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) N
    calc
      log (N : ℝ) ≤ log ((2 : ℝ) ^ t) := log_le_log hpos hpow.le
      _ = (t : ℝ) * log 2 := log_pow _ _
      _ ≤ (t : ℝ) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = _ := mul_one _
  have hmoment := density_moment_bound hblock k N t (by omega) (by
    intro j hj
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hj)).trans
      (Nat.pow_log_le_self 2 (by omega)))
  have hbound : log (N : ℝ) ^ 3 * ((r k N : ℝ) / N) ≤ log (N : ℝ) := calc
    _ ≤ (t : ℝ) ^ 3 * ((r k N : ℝ) / N) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlogpos.le ht _) (by positivity)
    _ ≤ 6 * C := hmoment.trans (mul_le_mul_of_nonneg_left (hC t) (by norm_num))
    _ ≤ _ := hlarge
  have hsquare : log (N : ℝ) ^ 2 * ((r k N : ℝ) / N) ≤ 1 := by
    apply le_of_mul_le_mul_left (a := log (N : ℝ)) _ hlogpos
    linarith
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos hlogpos)).mpr
  rw [← mul_div_assoc, div_le_one hpos] at hsquare
  simpa [mul_comm] using hsquare

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1
