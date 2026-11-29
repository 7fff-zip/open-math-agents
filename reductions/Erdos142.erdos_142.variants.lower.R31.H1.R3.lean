import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-! Qualitative density decay and the loss under interval squaring imply weighted decay. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3

open Filter Erdos142
open scoped Topology

/-- Qualitative Szemerédi density decay on dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 →
    Tendsto (fun j : ℕ => (r k (2 ^ j) : ℝ) / 2 ^ j) atTop (𝓝 0)

/-- On squaring the interval length, the loss of extremal density is
eventually bounded above by an arbitrarily small multiple of the inverse exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) / 2 ^ j - (r k (2 ^ (2*j)) : ℝ) / 2 ^ (2*j) ≤ ε / j

lemma bound_from_doubling (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (c : ℝ) (J : ℕ) (step : ∀ m ≥ J, d m - d (2*m) ≤ c / m)
    (j : ℕ) (hj : J ≤ j) (hp : 0 < j) : d j ≤ 2*c/j := by
  let u (n : ℕ) := 2^n * j
  have hu (n : ℕ) : j ≤ u n := Nat.le_mul_of_pos_left _ (by positivity)
  have grow : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => 2^n)
    · intro n
      exact Nat.le_mul_of_pos_right _ hp
    · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have lower (n : ℕ) : d j - 2*c/j ≤ d (u n) - 2*c/(u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hs := step (u n) (hj.trans (hu n))
      have he : u (n+1) = 2 * u n := by dsimp [u]; ring
      have hpos : (u n : ℝ) ≠ 0 := by exact_mod_cast (hp.trans_le (hu n)).ne'
      rw [he, Nat.cast_mul, Nat.cast_ofNat]
      apply ih.trans
      have hc : 2*c/(2*(u n : ℝ)) = c/(u n) := by field_simp
      rw [hc]
      linarith [show 2*c/(u n : ℝ) = 2*(c/(u n)) by ring]
  have hz := (hd.comp grow).sub
    ((tendsto_const_nhds (x := 2*c)).div_atTop (tendsto_natCast_atTop_atTop.comp grow))
  have hle := ge_of_tendsto hz (Eventually.of_forall lower)
  simpa using sub_nonpos.mp (show d j - 2*c/j ≤ 0 by simpa using hle)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H1 := by
  intro hqual hloss k hk he
  let d (j : ℕ) := (r k (2 ^ j) : ℝ) / 2 ^ j
  change Tendsto (fun j : ℕ => (j : ℝ) * d j) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hloss k hk he (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop J, eventually_gt_atTop (0 : ℕ)] with j hj hp
  have hb := bound_from_doubling d (hqual k hk he) (ε/4) J hJ j hj hp
  have hp' : (0 : ℝ) < j := by exact_mod_cast hp
  have hprod := (le_div_iff₀ hp').mp hb
  have hn : 0 ≤ (j : ℝ) * d j := by dsimp [d]; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  linarith [mul_comm (d j) (j : ℝ)]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3
