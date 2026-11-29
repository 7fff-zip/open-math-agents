import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12

/-! A reduction to a translate covering estimate and a multicolor van der Waerden bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3

open Erdos142 Filter Real

/-- Covering estimate for the chromatic number of the progression hypergraph.
Translate a maximum independent set in the integers. Among the shifts from
1-N to N-1, some shift covers at least a fraction r/(2N) of the uncovered
vertices. Iterating and assigning each vertex its first covering shift gives
the coloring below. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ (q : ℕ) (f : ℕ → Fin q),
      (q : ℝ) * (r k N : ℝ) ≤ 4 * N * log (N : ℝ) ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j}.IsAPOfLengthFree k

/-- A multicolor van der Waerden bound for prime lengths. This follows
by applying the quasipolynomial density theorem of OpenAI, Quasipolynomial
Bounds for Arithmetic Progressions, to a largest color class. -/
def H2 : Prop :=
  ∀ k : ℕ, Nat.Prime k → 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ), (q : ℝ) ≤ log (N : ℝ) ^ 4 → ∀ f : ℕ → Fin q,
      ∃ j : Fin q, ¬ {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j}.IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H1 := by
  intro cover ramsey
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hp hk
  have ht : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cover k hk, ramsey k hp hk, ht.eventually (eventually_ge_atTop 4)]
    with N hc hr hlog
  obtain ⟨q, f, hsize, hfree⟩ := hc
  have hq : log (N : ℝ) ^ 4 < q := by
    by_contra! h
    obtain ⟨j, hj⟩ := hr q h f
    exact hj (hfree j)
  change 4 ≤ log (N : ℝ) at hlog
  have hpos : 0 < log (N : ℝ) := by linarith
  have hprod : log (N : ℝ) ^ 4 * (r k N : ℝ) ≤ 4 * N * log (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hq.le (by positivity)).trans hsize
  have hsmall : (4 : ℝ) * N ≤ log (N : ℝ) * N :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  have hcancel : (r k N : ℝ) * log (N : ℝ) ^ 2 ≤ N := by
    apply (mul_le_mul_iff_left₀ (pow_pos hpos 2)).mp
    calc
      _ = log (N : ℝ) ^ 4 * (r k N : ℝ) := by ring
      _ ≤ 4 * N * log (N : ℝ) := hprod
      _ ≤ (log (N : ℝ) * N) * log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall hpos.le
      _ = _ := by ring
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact (le_div_iff₀ (by positivity)).mpr hcancel

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3
