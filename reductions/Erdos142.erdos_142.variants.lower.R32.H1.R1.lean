import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1

open Erdos142 Filter Real

/-- For each requested density, it suffices to find one interval of controlled length.
The quasipolynomial Szemerédi bound gives such a witness already near exp(m). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ᶠ m : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ log (M : ℝ) ≤ m ∧ r k M * m ^ 3 ≤ M

/-- Partition into full blocks of length M and at most one shorter block.
Translation into the first block preserves progression-freeness. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    r k N ≤ (N / M + 1) * r k M

lemma transfer (hblocks : H2) {k M N m : ℕ} (hk : 3 ≤ k)
    (hM : 0 < M) (hMN : M ≤ N) (hsparse : r k M * m ^ 3 ≤ M) :
    r k N * m ^ 3 ≤ N + N := by
  calc
    r k N * m ^ 3 ≤ ((N / M + 1) * r k M) * m ^ 3 :=
      Nat.mul_le_mul_right _ (hblocks k M N hk hM hMN)
    _ = (N / M + 1) * (r k M * m ^ 3) := Nat.mul_assoc _ _ _
    _ ≤ (N / M + 1) * M := Nat.mul_le_mul_left _ hsparse
    _ = N / M * M + M := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N + N := Nat.add_le_add (Nat.div_mul_le_self _ _) hMN

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32.H1 := by
  intro hlocal hblocks
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hdiv
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun N : ℕ ↦ ⌊log (N : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hlog
  filter_upwards [hfloor.eventually (hlocal k hk hdiv),
    hfloor.eventually (eventually_ge_atTop 8), eventually_gt_atTop (1 : ℕ)]
    with N hw hm hN
  let m := ⌊log (N : ℝ)⌋₊
  obtain ⟨M, hM, hlogM, hsparse⟩ := hw
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hpos := log_pos hN'
  have hMN : M ≤ N := by
    exact_mod_cast (log_le_log_iff (by exact_mod_cast hM) (by positivity : 0 < (N : ℝ))).mp
      (hlogM.trans (Nat.floor_le hpos.le))
  have hcard : (r k N : ℝ) * (m : ℝ) ^ 3 ≤ (N : ℝ) + N := by
    exact_mod_cast transfer hblocks hk hM hMN hsparse
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hround : log (N : ℝ) ≤ 2 * (m : ℝ) := by
    have : log (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hpower : 2 * log (N : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    calc
      _ ≤ 2 * (2 * (m : ℝ)) ^ 2 := by gcongr
      _ = 8 * (m : ℝ) ^ 2 := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  norm_num only [one_add_one_eq_two, Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  linarith [mul_le_mul_of_nonneg_left hpower (by positivity : 0 ≤ (r k N : ℝ))]

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1
