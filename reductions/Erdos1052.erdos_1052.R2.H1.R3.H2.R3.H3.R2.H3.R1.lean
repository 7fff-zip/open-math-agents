import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1


open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1
