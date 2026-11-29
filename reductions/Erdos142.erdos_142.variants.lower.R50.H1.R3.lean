import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

/-! Recover a pointwise density bound by testing a logarithmic weight on a translated extremizer. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3

open Erdos142 Filter Real

/-- Uniform logarithmically weighted mass bound for progression-free sets.
This is the finite-set estimate in the dyadic proof of Corollary 11.4 of
Quasipolynomial Bounds for Arithmetic Progressions, specialized to weight three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k →
    ∑ a ∈ A, (log (a : ℝ)) ^ 3 / (a : ℝ) ≤ C

/-- The extremal cardinality is attained in every translate of the interval. -/
def H2 : Prop :=
  ∀ k N t : ℕ, 3 ≤ k → ∃ A : Finset ℕ,
    A ⊆ Finset.Ioc t (t + N) ∧ (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H1 := by
  intro hmass htranslate
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk _
  obtain ⟨C, hC⟩ := hmass k hk
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (2 * C)),
    eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  change 2 * C ≤ log (N : ℝ) at hlarge
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hl := log_pos hn
  obtain ⟨A, hA, hfree, hcard⟩ := htranslate k N N hk
  have hsum : ∑ a ∈ A, log (N : ℝ) ^ 3 / (2 * (N : ℝ)) ≤ C := by
    apply le_trans (Finset.sum_le_sum ?_) (hC A hfree)
    intro a ha
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (hA ha)
    have hna : (N : ℝ) < a := by exact_mod_cast hlo
    have ha2 : (a : ℝ) ≤ (N : ℝ) + N := by exact_mod_cast hhi
    apply div_le_div₀ (by positivity)
      (pow_le_pow_left₀ hl.le (log_le_log (by linarith) hna.le) 3)
      (by linarith) (by linarith)
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  rw [← mul_div_assoc] at hsum
  have hmul := (div_le_iff₀ (by linarith : 0 < 2 * (N : ℝ))).mp hsum
  have hbound : (r k N : ℝ) * log (N : ℝ) ^ 2 ≤ N := by
    apply le_of_mul_le_mul_right (a := log (N : ℝ)) _ hl
    calc
      (r k N : ℝ) * log (N : ℝ) ^ 2 * log (N : ℝ) ≤ C * (2 * (N : ℝ)) := by
        simpa only [pow_succ, mul_assoc] using hmul
      _ ≤ (N : ℝ) * log (N : ℝ) := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  norm_num [show (1 : ℝ) + 1 = 2 by norm_num, rpow_two]
  exact (le_div_iff₀ (sq_pos_of_pos hl)).mpr hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3
