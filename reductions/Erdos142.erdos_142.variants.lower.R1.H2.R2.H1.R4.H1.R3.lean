import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R2_H1.R4.H1
-- Credit: @Dolcruz

/-!
# Consecutive k-block density ceiling and cofinal-length restriction for polynomial-patch source

`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4.H1` asks, for every `k ≥ 4`, for a
sparse amplified polynomial-patch correlation source on `k`-AP-free subsets `S ⊆ Icc 1 N` inside
the log-log budget `p ^ (1 - ν / 2) + C₁ ≤ log (log N)`.

We split off two elementary reductions:
1. `H1` (Consecutive `k`-block density ceiling): any `k`-AP-free subset `S ⊆ Icc 1 N` (`2 ≤ k`)
   misses at least one element from each block of `k` consecutive integers, giving
   `k * S.card ≤ (k - 1) * (N + k - 1)`.
2. `H2` (Cofinal-length patch source under large scale and explicit density ceiling): the patch
   source quantified only over cofinally many progression lengths `k` and restricted to instances
   with `2 * k ^ 2 ≤ N` and `2 * k * S.card ≤ (2 * k - 1) * N`.

In `main`, given `k₀ ≥ 4`, we choose `k ≥ k₀` from `H2`, enlarge `C₁` to
`max C₁ (log (log (2 * k ^ 2)))` to enforce `2 * k ^ 2 ≤ N` automatically from the log-log budget,
transfer `k₀`-AP-freeness to `k`-AP-freeness, and derive `2 * k * S.card ≤ (2 * k - 1) * N` from `H1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3

open Filter Real
open scoped Topology

/-- Consecutive `k`-block density ceiling: any `k`-AP-free subset `S ⊆ Icc 1 N` (`2 ≤ k`) satisfies
`k * S.card ≤ (k - 1) * (N + k - 1)`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    k * S.card ≤ (k - 1) * (N + k - 1)

/-- Cofinal-length polynomial-patch source restricted to large ambient scales `2 * k ^ 2 ≤ N` and
sets satisfying the explicit density ceiling `2 * k * S.card ≤ (2 * k - 1) * N`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ (s : ℕ) (ν c B D p₀ C₁ : ℝ),
    0 < ν ∧ ν < 1 ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    ∀ (N : ℕ) (S : Finset ℕ) (p : ℝ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      2 * k * S.card ≤ (2 * k - 1) * N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
      p₀ ≤ p → p ^ (1 - ν / 2) + C₁ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (d M a q : ℕ) (U G : ℝ) (w : Fin d → ℕ)
        (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
        (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
        (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
          {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
            (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
        (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧
        LipschitzWith L Φ ∧
        0 < q ∧ (∀ n < M, a + q * n ∈ Finset.Icc 1 N) ∧ 1 ≤ U ∧
        Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) ∧ (L : ℝ) + 1 ≤ Real.exp U ∧
        Real.log ((d : ℝ) + 1) ≤ B * Real.log (2 + p) ∧
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ∧
        0 < G ∧ c * p ^ ν ≤ Real.log G ∧
        Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
          ((if a + q * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
            ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
              (Sum.elim (fun _ : Unit ↦ (n : ℝ))
                (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
          (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4.H1 := by
  intro hblock hcore k₀ hk₀
  obtain ⟨k, hk₀k, s, ν, c, B, D, p₀, C₁, hν, hν1, hc, hB, hD, hstep⟩ := hcore k₀
  have hk4 : 4 ≤ k := le_trans hk₀ hk₀k
  let C₁' : ℝ := max C₁ (Real.log (Real.log (2 * (k : ℝ) ^ 2)))
  refine ⟨s, ν, c, B, D, p₀, C₁', hν, hν1, hc, hB, hD, ?_⟩
  intro N S p hN2 hS hpos hfree₀ hp hp₀ hbudget'
  have hp2 : (2 : ℝ) ≤ p := by rw [hp]; exact le_max_left _ _
  have hp_pow_pos : (0 : ℝ) < p ^ (1 - ν / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hloglog_lt : Real.log (Real.log (2 * (k : ℝ) ^ 2)) < Real.log (Real.log (N : ℝ)) := by
    have hC : Real.log (Real.log (2 * (k : ℝ) ^ 2)) ≤ C₁' := le_max_right _ _
    linarith
  have h2k2_ge32 : (32 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    nlinarith
  have hlog2k2_pos : 0 < Real.log (2 * (k : ℝ) ^ 2) :=
    Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_lt : Real.log (2 * (k : ℝ) ^ 2) < Real.log (N : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr hloglog_lt
    rwa [Real.exp_log hlog2k2_pos, Real.exp_log hlogN_pos] at hexp
  have hN_gt : 2 * (k : ℝ) ^ 2 < (N : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log (by linarith), Real.exp_log (by exact_mod_cast (show 0 < N by omega))] at hexp
  have hN_ge : 2 * k ^ 2 ≤ N := by
    have hN_gt_nat : 2 * k ^ 2 < N := by exact_mod_cast hN_gt
    omega
  have hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hAP⟩
    exact hfree₀ ⟨a, d, hd, fun i hi => hAP i (lt_of_lt_of_le hi hk₀k)⟩
  have hceil : k * S.card ≤ (k - 1) * (N + k - 1) :=
    hblock k N S (by omega) hS hfree
  have hdens : 2 * k * S.card ≤ (2 * k - 1) * N := by
    have hmul : 2 * (k * S.card) ≤ 2 * ((k - 1) * (N + k - 1)) := Nat.mul_le_mul_left 2 hceil
    have hsq : 2 * (k - 1) * (k - 1) ≤ N := by
      have h1 : (k - 1) * (k - 1) ≤ k ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
      calc 2 * (k - 1) * (k - 1)
          = 2 * ((k - 1) * (k - 1)) := by ring
        _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
        _ ≤ N := hN_ge
    have hk_sub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hN_add : N + k - 1 = N + (k - 1) := by omega
    rw [hN_add] at hmul
    rw [hk_sub]
    nlinarith
  have hbudget : p ^ (1 - ν / 2) + C₁ ≤ Real.log (Real.log (N : ℝ)) := by
    have hC : C₁ ≤ C₁' := le_max_left _ _
    linarith
  exact hstep N S p hN_ge hS hpos hdens hfree hp hp₀ hbudget

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3
