import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11

/-! A qualitative density bound and a quantitative threshold-halving estimate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R11

/-- Qualitative Szemerédi bound: each fixed positive density is crossed. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ j : ℕ, (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ δ

/-- Once a density threshold is crossed, bound the additional scales needed
to cross half that threshold. The starting scale is arbitrary. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
    (n : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤ η →
    (2 * (n : ℝ)) * ((r k (4 ^ (j + n)) : ℝ) / (4 : ℝ) ^ (j + n)) ≤ η

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11.H2 := by
  intro hqual hhalf k hk ε hε
  let D (j : ℕ) : ℝ := (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hanti : Antitone D := blockDensity_antitone (by omega)
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hhalf k hk η hη)
  have hp (m : ℕ) : 0 < ((2 ^ m : ℕ) : ℝ) := by positivity
  obtain ⟨J, hJ⟩ := hqual k hk _ (div_pos hη (hp M))
  have hb (m : ℕ) (hm : M ≤ m) :
      ((2 ^ m : ℕ) : ℝ) * D (J + 2 ^ m) ≤ η := by
    induction m, hm using Nat.le_induction with
    | base =>
      apply le_trans (mul_le_mul_of_nonneg_left (hanti (Nat.le_add_right J (2 ^ M))) (hp M).le)
      simpa only [mul_comm] using (le_div_iff₀ (hp M)).mp hJ
    | succ m hm ih =>
      have hlarge : M ≤ 2 ^ m := hm.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
      have hs := hM (2 ^ m) hlarge (J + 2 ^ m) ih
      change 2 * ((2 ^ m : ℕ) : ℝ) * D (J + 2 ^ m + 2 ^ m) ≤ η at hs
      simpa only [pow_succ, Nat.mul_two, Nat.cast_add, ← add_assoc, two_mul] using hs
  filter_upwards [eventually_ge_atTop (2 * J + 2 ^ M)] with j hj
  let m := Nat.log 2 (j - J)
  have hm : M ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlow : 2 ^ m ≤ j - J := Nat.pow_log_le_self 2 (by
    have := Nat.two_pow_pos M
    omega)
  have hhigh : j - J < 2 ^ m * 2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (j - J)
  have hJJ : 2 * J ≤ j := (Nat.le_add_right _ _).trans hj
  have hjR : (j : ℝ) ≤ 4 * ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 4 * 2 ^ m by omega)
  have hnon : 0 ≤ D j := by dsimp [D]; positivity
  change (j : ℝ) * D j ≤ ε
  calc
    _ ≤ (4 * ((2 ^ m : ℕ) : ℝ)) * D (J + 2 ^ m) :=
      mul_le_mul hjR (hanti (by omega)) hnon (by positivity)
    _ = 4 * (((2 ^ m : ℕ) : ℝ) * D (J + 2 ^ m)) := mul_assoc _ _ _
    _ ≤ 4 * η := mul_le_mul_of_nonneg_left (hb m hm) (by norm_num)
    _ = ε := by dsimp [η]; ring

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2
