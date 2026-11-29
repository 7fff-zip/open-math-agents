import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H2.R3
-- Credit: @Dolcruz

/-!
# Mod-3 residue-class balance and scale threshold 256 for balanced k >= 6 density increment

`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1.H2` asks for a single-step
quasi-polynomial density increment for half- and parity-balanced `k`-AP-free subsets (`k ≥ 6`).

For any `A ≥ 4` and `B ≥ 1`, every nonempty `S ⊆ Icc 1 N` satisfies
`Real.exp (A * Real.log (4 * N / |S|) ^ B) ≥ Real.exp (4 * Real.log 4) = 256`, which forces
`256 ≤ N` and guarantees that every residue-class progression `r + q * j` (`1 ≤ q ≤ 12`, `r < q`,
length `(N - r) / q`) lies inside `Icc 1 N` with length at least `N / exp (A * log (4N/|S|)^B)`.

1. `H1`: General `q`-progression scale and admissibility lemma (`1 ≤ q ≤ 12`, `4 ≤ A`, `1 ≤ B`).
2. `H2`: The `k ≥ 6` density-increment core further restricted to `256 ≤ N` and mod-3 balanced
   subsets (all three residue classes `0 + 3*j`, `1 + 3*j`, `2 + 3*j` below density
   `(1 + c0) * (|S| / N)`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3

open Erdos142 Real Finset

/-- General `q`-progression scale and admissibility lemma: for `4 ≤ A`, `1 ≤ B`, and `1 ≤ q ≤ 12`,
the quasi-polynomial scale condition forces `256 ≤ N` and makes every residue-class progression
`r + q * j` (`r < q`, `1 ≤ j ≤ (N - r) / q`) admissible with length at least
`N / exp (A * log (4 * N / |S|) ^ B)`. -/
def H1 : Prop :=
  ∀ (q N : ℕ) (S : Finset ℕ) (A B : ℝ), 1 ≤ q → q ≤ 12 → 4 ≤ A → 1 ≤ B →
    S ⊆ Finset.Icc 1 N → 0 < S.card →
    Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
    256 ≤ N ∧
      (∀ r : ℕ, r < q → 1 ≤ (N - r) / q) ∧
      (∀ r : ℕ, r < q → ∀ j ∈ Finset.Icc 1 ((N - r) / q), r + q * j ∈ Finset.Icc 1 N) ∧
      (∀ r : ℕ, r < q →
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
          (((N - r) / q : ℕ) : ℝ))

/-- Balanced `k ≥ 6` density-increment core additionally restricted to `256 ≤ N` and all three
mod-3 residue classes balanced. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 256 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) →
        (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ) →
        (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1.H2 := by
  intro hadm hcore k hk
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore k hk
  let A' : ℝ := max A 4
  have hA'_geA : A ≤ A' := le_max_left A 4
  have hA'_ge4 : 4 ≤ A' := le_max_right A 4
  refine ⟨A', B, c0, by linarith, hB, hc0, ?_⟩
  intro N S _ hS hfree hpos hscale' hb1 hb2 hb3 hb4
  obtain ⟨hN256, hlen, hprog, hscale_q⟩ := hadm 3 N S A' B (by omega) (by omega) hA'_ge4 hB hS hpos hscale'
  by_cases h0 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨0, 3, N / 3, by omega, by simpa using hlen 0 (by omega),
      by simpa using hprog 0 (by omega), by simpa using hscale_q 0 (by omega), h0⟩
  by_cases h1 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨1, 3, (N - 1) / 3, by omega, hlen 1 (by omega),
      hprog 1 (by omega), hscale_q 1 (by omega), h1⟩
  by_cases h2 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ)
  · exact ⟨2, 3, (N - 2) / 3, by omega, hlen 2 (by omega),
      hprog 2 (by omega), hscale_q 2 (by omega), h2⟩
  push Not at h0 h1 h2
  have hS_le_N : S.card ≤ N := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc] at h
    omega
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hu_nn : 0 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hS_pos]
    have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS_le_N
    linarith
  have huB_nn : 0 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := Real.rpow_nonneg hu_nn B
  have hexp_le : Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      Real.exp (A' * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'_geA huB_nn)
  obtain ⟨a, d, M, hd, hM1, hmem, hMlen, hMdens⟩ :=
    hstep N S hN256 hS hfree hpos (hexp_le.trans hscale') hb1 hb2 hb3 hb4 h0 h1 h2
  refine ⟨a, d, M, hd, hM1, hmem, ?_, hMdens⟩
  have hdiv : (N : ℝ) / Real.exp (A' * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le
  exact hdiv.trans hMlen

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3
