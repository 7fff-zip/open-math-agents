import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2
import Mathlib

/-!
# Finite-field affine normalization for cofinal prime-field bounds (`Erdos142.R4.H1.R7.H2.R2.H2.R2`)

`OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H2` asks, for every `K`, for some `k ≥ K`
and `ε > 0` such that for all sufficiently large primes `p`, every `k`-AP-free subset
`E : Finset (ZMod p)` satisfies `(E.card : ℝ) ≤ p / (log p) ^ (1 + ε)`.

By 2-transitivity of the affine group on the finite field `ZMod p`:
1. `H1`: Any `k`-AP-free subset `E : Finset (ZMod p)` with `2 ≤ E.card` maps via an invertible
   affine transformation to a `k`-AP-free subset `E'` of equal cardinality containing `0` and `1`.
2. `H2`: The cofinal prime-field saving restricted to normalized `k`-AP-free sets `E : Finset (ZMod p)`
   with `0 ∈ E` and `1 ∈ E`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2

open Filter Real

/-- Affine 2-transitivity normalization in `ZMod p`: every `k`-AP-free subset `E : Finset (ZMod p)`
of size at least `2` is affinely equivalent to a `k`-AP-free subset containing `0` and `1`. -/
def H1 : Prop :=
  ∀ (k p : ℕ), p.Prime → ∀ E : Finset (ZMod p), 2 ≤ E.card →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    ∃ E' : Finset (ZMod p), E'.card = E.card ∧ (0 : ZMod p) ∈ E' ∧ (1 : ZMod p) ∈ E' ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E'

/-- Cofinal prime-field saving beyond one logarithm restricted to normalized `k`-AP-free subsets
`E : Finset (ZMod p)` with `0 ∈ E` and `1 ∈ E`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E → (1 : ZMod p) ∈ E →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, ε, hε, hbound⟩ := h2 K
  refine ⟨k, hK, ε, hε, ?_⟩
  have hlog_o := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 + ε)⁻¹ by positivity)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hle_p : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ^ (1 + ε) ≤ (p : ℝ) := by
    have hev := (hlog_o.bound (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with p hp hp2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have h1 : Real.log (p : ℝ) ≤ (p : ℝ) ^ (1 + ε)⁻¹ := by
      simpa [Real.norm_of_nonneg hlog_nn,
        Real.norm_of_nonneg (Real.rpow_nonneg hp_nn _)] using hp
    calc Real.log (p : ℝ) ^ (1 + ε)
        ≤ ((p : ℝ) ^ (1 + ε)⁻¹) ^ (1 + ε) := Real.rpow_le_rpow hlog_nn h1 (by linarith)
      _ = (p : ℝ) ^ ((1 + ε)⁻¹ * (1 + ε)) := (Real.rpow_mul hp_nn _ _).symm
      _ = (p : ℝ) ^ (1 : ℝ) := by rw [inv_mul_cancel₀ (by linarith)]
      _ = (p : ℝ) := Real.rpow_one _
  filter_upwards [hbound, hle_p, Filter.eventually_ge_atTop 2] with p hbp hlp hp2 hp E hfree
  by_cases hcard : 2 ≤ E.card
  · obtain ⟨E', hE'card, h0, h1mem, hfree'⟩ := h1 k p hp E hcard hfree
    rw [← hE'card]
    exact hbp hp E' h0 h1mem hfree'
  · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
    have hpow_pos : 0 < Real.log (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hlog_pos _
    have h1_le : (1 : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε) :=
      (le_div_iff₀ hpow_pos).mpr (by simpa using hlp)
    exact hE1.trans h1_le

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2
