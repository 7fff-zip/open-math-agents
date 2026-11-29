import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1
import Mathlib

/-!
# Block density ceiling and cofinal-length restriction for sparse density increment (`Erdos142.R4.H1.R6.H2.R1.H1.R3`)

`OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1.H1` asks, for every length `k ≥ 4`,
for a sparse affine density increment preserving `C * p ^ β + R ≤ log (log N)`.

We isolate the consecutive-block density ceiling and reduce to arbitrarily large lengths:
1. `H1`: Any `k`-AP-free subset `S ⊆ Icc 1 N` (`k ≥ 2`) omits at least one element from every
   consecutive block of length `k`, yielding `k * S.card ≤ (k - 1) * (N + k - 1)`.
2. `H2`: The sparse density increment for arbitrarily large lengths `k ≥ K` (`4 ≤ k`),
   restricted to intervals `2 * k ^ 2 ≤ N` and sets obeying `2 * k * S.card ≤ (2 * k - 1) * N`.

Raising `R₀` forces `2 * k ^ 2 ≤ N` directly from `C * p ^ β + R ≤ log (log N)`, at which
scale `H1` immediately supplies `2 * k * S.card ≤ (2 * k - 1) * N`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3

open Erdos142 Real Finset

/-- Consecutive `k`-block partition bound `k * S.card ≤ (k - 1) * (N + k - 1)` for `k`-AP-free
subsets of `Icc 1 N` (`k ≥ 2`). -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    k * S.card ≤ (k - 1) * (N + k - 1)

/-- Sparse affine density increment for arbitrarily large lengths `k ≥ K` (`4 ≤ k`), restricted
to intervals `2 * k ^ 2 ≤ N` and sets satisfying `2 * k * S.card ≤ (2 * k - 1) * N`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧
    ∃ (β C T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ (N : ℕ) (S : Finset ℕ),
        2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → C * p ^ β + R ≤ Real.log (Real.log (N : ℝ)) →
          ∃ (a q M : ℕ), 0 < q ∧ 2 ≤ M ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
            let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
            let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧ p' + 1 ≤ p ∧ C * p' ^ β + R ≤ Real.log (Real.log (M : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨k', hkk', hk'4, β, C, T, R₀, hβ, hβ1, hC, hstep⟩ := h2 k
  let R₀' : ℝ := max R₀ (Real.log (Real.log (2 * (k' : ℝ) ^ 2)) + 1)
  refine ⟨β, C, T, R₀', hβ, hβ1, hC, ?_⟩
  intro R hR N S hN2 hS hpos hfree p hTp hbud
  have hR_ge_R0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR_ge_log : Real.log (Real.log (2 * (k' : ℝ) ^ 2)) + 1 ≤ R := (le_max_right _ _).trans hR
  have hp2 : (2 : ℝ) ≤ p := le_max_left 2 _
  have hCp_nn : 0 ≤ C * p ^ β := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) β)
  have hll_gt : Real.log (Real.log (2 * (k' : ℝ) ^ 2)) < Real.log (Real.log (N : ℝ)) := by linarith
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
    have h1' : 2 * k' * S.card ≤ 2 * ((k' - 1) * (N + k' - 1)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hceil
    have h2' : 2 * (k' - 1) * (k' - 1) ≤ N := by
      have hsq : (k' - 1) * (k' - 1) ≤ k' ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (Nat.sub_le k' 1) (Nat.sub_le k' 1)
      have h2sq : 2 * ((k' - 1) * (k' - 1)) ≤ 2 * k' ^ 2 := Nat.mul_le_mul_left 2 hsq
      have hmul : 2 * (k' - 1) * (k' - 1) = 2 * ((k' - 1) * (k' - 1)) := by ring
      omega
    have h3' : 2 * ((k' - 1) * (N + k' - 1)) = (2 * k' - 2) * N + 2 * (k' - 1) * (k' - 1) := by
      zify [show 1 ≤ k' by omega, show 2 ≤ 2 * k' by omega, show 1 ≤ N + k' by omega]
      ring
    have h4' : (2 * k' - 2) * N + N = (2 * k' - 1) * N := by
      zify [show 2 ≤ 2 * k' by omega, show 1 ≤ 2 * k' by omega]
      ring
    omega
  exact hstep R hR_ge_R0 N S hN_ge hS hpos hdens hfree' hTp hbud

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3
