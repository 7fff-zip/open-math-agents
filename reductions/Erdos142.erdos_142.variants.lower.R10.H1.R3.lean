import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10

/-! A reduction through the chromatic number of the progression hypergraph on an interval. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3

open Erdos142 Filter Real

/-- Cover the interval by translates of a largest progression-free set, assigning
each point the colour of the first translate containing it. A random integer shift
in the difference interval hits each point with probability at least r k N / (2*N). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i}.IsAPOfLengthFree k) ∧
      (q : ℝ) * (r k N : ℝ) ≤ 4 * N * log N

/-- A quantitative multicolour van der Waerden bound. Every colouring of a
sufficiently long interval avoiding monochromatic k-term progressions needs
at least the fourth power of its logarithmic length in colours. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i}.IsAPOfLengthFree k) →
      (log N) ^ 4 ≤ (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H1 := by
  intro hcover hcolour
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk heven
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcover k hk heven, hcolour k hk heven,
    hlog.eventually (eventually_ge_atTop (4 : ℝ))] with N hc hw hN
  obtain ⟨q, c, hfree, hsize⟩ := hc
  have hlarge := (mul_le_mul_of_nonneg_right (hw q c hfree)
    (Nat.cast_nonneg (r k N))).trans hsize
  have hfour : 4 ≤ log (N : ℝ) := hN
  have hpos : 0 < log (N : ℝ) := by linarith
  norm_num [Real.rpow_ofNat]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  calc
    (r k N : ℝ) * log N ^ 2 * log N ^ 2 = log N ^ 4 * (r k N : ℝ) := by ring
    _ ≤ 4 * N * log N := hlarge
    _ ≤ (N : ℝ) * log N ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hpos.le) (sub_nonneg.mpr hfour)]

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3
