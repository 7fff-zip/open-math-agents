import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ G : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Nat.gcd (ordCompl[3] (n.factorization 2)) (2 ^ n.factorization 2 + 1) ≤ G

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
