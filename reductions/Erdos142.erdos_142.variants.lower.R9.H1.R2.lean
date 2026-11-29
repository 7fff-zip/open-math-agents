import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

/-!
For the dyadic density d(j), the loss d(j) - d(2j) is at most d(j).
Thus the desired rate implies the one-sided loss estimate below. Conversely,
along j, 2j, 4j, ... the loss bounds sum to 2ε/j, and qualitative density
decay controls the limit at the far end.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2

open Erdos142 Filter
open scoped Topology

/-- Qualitative Szemerédi density decay along powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Tendsto (fun j : ℕ => (r k (2 ^ j) : ℝ) / 2 ^ j) atTop (𝓝 0)

/-- Squaring the interval length costs at most ε/j in extremal density,
eventually for each ε. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / 2 ^ j - (r k (2 ^ (2 * j)) : ℝ) / 2 ^ (2 * j) ≤ ε / j

/-- The excess over 2c/j increases along j, 2j, 4j, ... and is bounded
above by a sequence tending to zero. -/
lemma density_le_of_drop (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c) {J : ℕ}
    (hdrop : ∀ m ≥ J, d m - d (2 * m) ≤ c / m)
    {j : ℕ} (hj : J ≤ j) (hjpos : 0 < j) : d j ≤ 2 * c / j := by
  have hstep (m : ℕ) (hm : J ≤ m) :
      d m - 2 * c / m ≤ d (2 * m) - 2 * c / (2 * m : ℕ) := by
    have heq : 2 * c / ((2 * m : ℕ) : ℝ) = c / m := by
      push_cast
      ring
    rw [heq]
    linarith [hdrop m hm, show 2 * c / (m : ℝ) = 2 * (c / m) by ring]
  let s (n : ℕ) := 2 ^ n * j
  have hs (n : ℕ) : j ≤ s n := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have hexcess (n : ℕ) : d j - 2 * c / j ≤ d (s n) - 2 * c / s n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have heq : s (n + 1) = 2 * s n := by dsimp [s]; rw [pow_succ]; ring
      rw [heq]
      exact ih.trans (hstep _ (hj.trans (hs n)))
  have htop : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono (fun n => show 2 ^ n ≤ s n from Nat.le_mul_of_pos_right _ hjpos)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have hlim : d j - 2 * c / j ≤ 0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds (hd.comp htop) (fun n =>
      (hexcess n).trans (sub_le_self _ (by positivity)))
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9.H1 := by
  intro hqual hloss k hk
  let d (j : ℕ) := (r k (2 ^ j) : ℝ) / 2 ^ j
  change Tendsto (fun j : ℕ => (j : ℝ) * d j) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hloss k hk (ε / 4) (by positivity))
  filter_upwards [eventually_ge_atTop J, eventually_gt_atTop (0 : ℕ)] with j hj hp
  have hbound := density_le_of_drop d (hqual k hk) (by positivity : 0 ≤ ε / 4) hJ hj hp
  have hpos : (0 : ℝ) < j := by exact_mod_cast hp
  have hdpos : 0 ≤ d j := by dsimp [d]; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hpos.le hdpos)]
  linarith [(le_div_iff₀ hpos).mp hbound, mul_comm (d j) (j : ℝ)]

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2
