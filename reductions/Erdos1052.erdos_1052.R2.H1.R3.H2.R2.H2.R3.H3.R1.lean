import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3_H3_R1


open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A →
      (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + P.card ≤
        n.factorization 2 + 1 →
      (∏ p ∈ P, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ P, p) →
      (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
        (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3_H3_R1
