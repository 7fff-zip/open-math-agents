import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-! Qualitative density decay and the loss in density on squaring the interval length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3

open Erdos142 Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Tendsto (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j -
        (r k (2 ^ (2 * j)) : ℝ) / (2 : ℝ) ^ (2 * j) ≤ δ / j

lemma weighted_decay {d : ℕ → ℝ} (hn : ∀ j, 0 ≤ d j)
    (hz : Tendsto d atTop (𝓝 0))
    (hloss : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, d j - d (2 * j) ≤ δ / j) :
    Tendsto (fun j : ℕ => (j : ℝ) * d j) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hloss (ε / 4) (by positivity))
  filter_upwards [eventually_ge_atTop J, eventually_gt_atTop (0 : ℕ)] with j hj hp
  have advance (n : ℕ) (hnJ : J ≤ n) (hnp : 0 < n) :
      d n - ε / (2 * n) ≤ d (2 * n) - ε / (2 * (2 * n)) := by
    have h := hJ n hnJ
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnp
    change d n - d (2 * n) ≤ ε / 4 / n at h
    field_simp [ne_of_gt hnR] at h ⊢
    nlinarith
  have bound (m : ℕ) :
      d j - ε / (2 * j) ≤ d (2 ^ m * j) - ε / (2 * ((2 ^ m * j : ℕ) : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_comm (2 ^ m), mul_assoc]
      have hm : j ≤ 2 ^ m * j := Nat.le_mul_of_pos_left _ (by positivity)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        ih.trans (advance _ (hj.trans hm) (hp.trans_le hm))
  have htop : Tendsto (fun m : ℕ => 2 ^ m * j) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right _ hp)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have hlim : d j - ε / (2 * j) ≤ 0 :=
    ge_of_tendsto' (hz.comp htop) fun m =>
      (bound m).trans (sub_le_self _ (by positivity))
  have hjR : (0 : ℝ) < j := by exact_mod_cast hp
  have hcap := (le_div_iff₀ (show 0 < 2 * (j : ℝ) by positivity)).mp (sub_nonpos.mp hlim)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hjR.le (hn j))]
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H2 := by
  intro hqual hloss k hk hodd
  exact weighted_decay (fun _ => by positivity) (hqual k hk hodd) (hloss k hk hodd)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3
