import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R1

/-! Cauchy condensation converts sparse finite density estimates into a summable bound
for the prefix densities of any progression-free set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- An inverse-square density bound is needed only at the scales indexed by powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ᶠ t : ℕ in atTop,
    4 ^ t * r k (4 ^ (2 ^ t)) ≤ 4 ^ (2 ^ t)

/-- Convergence of the prefix densities on geometric scales controls reciprocal mass. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) [DecidablePred (· ∈ A)],
    Summable (fun j : ℕ =>
      (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) / (4 : ℝ) ^ j) →
    Summable (A.indicator (fun n => (n : ℝ)⁻¹))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1.H1 := by
  classical
  intro hfinite hmass A hdiv k hk
  by_contra hno
  have hk' : 1 < k := by omega
  have hfree := (apFree_iff hk').2 hno
  let f := fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hpos (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hsum : Summable f := by
    apply (summable_condensed_iff_of_nonneg hpos
      (fun _ _ _ hij => blockDensity_antitone hk' hij)).mp
    apply Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
    filter_upwards [hfinite k hk] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hpos _))]
    change (2 : ℝ) ^ t * ((r k (4 ^ (2 ^ t)) : ℝ) / 4 ^ (2 ^ t)) ≤ (1 / 2 : ℝ) ^ t
    calc
      _ ≤ (2 : ℝ) ^ t * (1 / (4 : ℝ) ^ t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact_mod_cast ht
      _ = _ := by rw [mul_one_div, ← div_pow]; norm_num
  apply hdiv
  apply hmass A
  apply hsum.of_nonneg_of_le (fun j => by positivity)
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_r (Finset.filter_subset _ _) (fun T hT hAP =>
    hfree T (fun x hx => (Finset.mem_filter.mp (hT hx)).2) hAP)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1
