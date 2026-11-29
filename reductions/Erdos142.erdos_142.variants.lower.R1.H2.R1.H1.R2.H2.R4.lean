import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2
import Mathlib

/-!
# Block density ceiling and cofinal-length restriction for k >= 6 halving increment (`Erdos142.R1.H2.R1.H1.R2.H2.R4`)

`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2.H2` asks, for every length `k ≥ 6`,
for a square-root halving density increment on `k`-AP-free subsets `S ⊆ Icc 1 N`.

We separate the elementary combinatorial density ceiling from the open halving core:
1. `H1`: Any `k`-AP-free subset `S ⊆ Icc 1 N` (`k ≥ 2`) omits at least one element from every
   consecutive block of length `k`, yielding `k * S.card ≤ (k - 1) * (N + k - 1)`.
2. `H2`: The square-root halving density increment for arbitrarily large lengths `k ≥ K` (`6 ≤ k`),
   restricted to intervals `2 * k ^ 2 ≤ N` and sets obeying the strict density ceiling
   `2 * k * S.card ≤ (2 * k - 1) * N`.

Enlarging `L` forces `2 * k ^ 2 ≤ N` from `L * √p ≤ log (log N)` and `2 ≤ p`, at which scale `H1`
immediately supplies `2 * k * S.card ≤ (2 * k - 1) * N`, while `k ≤ k'` preserves AP-freeness.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4

open Erdos142 Real Finset

/-- Partitioning `{1, …, N}` into consecutive blocks of length `k` forces any `k`-AP-free subset
`S ⊆ Icc 1 N` (`k ≥ 2`) to satisfy `k * S.card ≤ (k - 1) * (N + k - 1)`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    k * S.card ≤ (k - 1) * (N + k - 1)

/-- Square-root halving density increment for arbitrarily large lengths `k ≥ K` (`6 ≤ k`),
restricted to large intervals `2 * k ^ 2 ≤ N` and sets below the block density ceiling
`2 * k * S.card ≤ (2 * k - 1) * N`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 6 ≤ k ∧ ∃ D L T : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    2 * k * S.card ≤ (2 * k - 1) * N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T < p → L * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨k', hkk', hk'6, D, L, T, hD, hstep⟩ := h2 k
  let L' : ℝ := max (max L 0) (Real.log (Real.log (2 * (k' : ℝ) ^ 2)) / Real.sqrt 2 + 1)
  refine ⟨D, L', T, hD, ?_⟩
  intro N S hN2 hS hpos hfree p hTp hL'
  have hp2 : (2 : ℝ) ≤ p := le_max_left 2 _
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt p := Real.sqrt_le_sqrt hp2
  have hL'_ge_L : L ≤ L' := le_trans (le_max_left L 0) (le_max_left _ _)
  have hL'_ge0 : 0 ≤ L' := le_trans (le_max_right L 0) (le_max_left _ _)
  have hL'_ge_log : Real.log (Real.log (2 * (k' : ℝ) ^ 2)) / Real.sqrt 2 + 1 ≤ L' :=
    le_max_right _ _
  have hL_bound : L * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_right hL'_ge_L (Real.sqrt_nonneg p)) hL'
  have hll_gt : Real.log (Real.log (2 * (k' : ℝ) ^ 2)) < Real.log (Real.log (N : ℝ)) := by
    have hmul1 : (Real.log (Real.log (2 * (k' : ℝ) ^ 2)) / Real.sqrt 2 + 1) * Real.sqrt 2
        ≤ L' * Real.sqrt 2 := mul_le_mul_of_nonneg_right hL'_ge_log hsqrt2_pos.le
    have hmul2 : L' * Real.sqrt 2 ≤ L' * Real.sqrt p :=
      mul_le_mul_of_nonneg_left hsqrt_le hL'_ge0
    have hsimp : (Real.log (Real.log (2 * (k' : ℝ) ^ 2)) / Real.sqrt 2 + 1) * Real.sqrt 2 =
        Real.log (Real.log (2 * (k' : ℝ) ^ 2)) + Real.sqrt 2 := by
      rw [add_mul, div_mul_cancel₀ _ hsqrt2_pos.ne', one_mul]
    linarith
  have hk'2_pos : (1 : ℝ) < Real.log (2 * (k' : ℝ) ^ 2) := by
    have hge : (4 : ℝ) ≤ 2 * (k' : ℝ) ^ 2 := by
      have hk'r : (6 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'6
      nlinarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) hge)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_lt : Real.log (2 * (k' : ℝ) ^ 2) < Real.log (N : ℝ) := by
    by_contra hle
    push_neg at hle
    have := Real.log_le_log hlogN_pos hle
    linarith
  have hN_ge_real : 2 * (k' : ℝ) ^ 2 ≤ (N : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := Real.log_lt_log (by positivity) hlt
    linarith
  have hN_ge : 2 * k' ^ 2 ≤ N := by exact_mod_cast hN_ge_real
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k', a + i * d ∈ S := by
    rintro ⟨a, d, hd, hAP⟩
    exact hfree ⟨a, d, hd, fun i hi => hAP i (lt_of_lt_of_le hi hkk')⟩
  have hceil : k' * S.card ≤ (k' - 1) * (N + k' - 1) := h1 k' N S (by omega) hS hfree'
  have hdens : 2 * k' * S.card ≤ (2 * k' - 1) * N := by
    have h1 : 2 * k' * S.card ≤ 2 * ((k' - 1) * (N + k' - 1)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hceil
    have h2 : 2 * (k' - 1) * (k' - 1) ≤ N := by
      have hsq : (k' - 1) * (k' - 1) ≤ k' ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (Nat.sub_le k' 1) (Nat.sub_le k' 1)
      have h2sq : 2 * ((k' - 1) * (k' - 1)) ≤ 2 * k' ^ 2 := Nat.mul_le_mul_left 2 hsq
      have hmul : 2 * (k' - 1) * (k' - 1) = 2 * ((k' - 1) * (k' - 1)) := by ring
      omega
    have h3 : 2 * ((k' - 1) * (N + k' - 1)) = (2 * k' - 2) * N + 2 * (k' - 1) * (k' - 1) := by
      zify [show 1 ≤ k' by omega, show 2 ≤ 2 * k' by omega, show 1 ≤ N + k' by omega]
      ring
    have h4 : (2 * k' - 2) * N + N = (2 * k' - 1) * N := by
      zify [show 2 ≤ 2 * k' by omega, show 1 ≤ 2 * k' by omega]
      ring
    omega
  exact hstep N S hN_ge hS hpos hdens hfree' hTp hL_bound

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4
