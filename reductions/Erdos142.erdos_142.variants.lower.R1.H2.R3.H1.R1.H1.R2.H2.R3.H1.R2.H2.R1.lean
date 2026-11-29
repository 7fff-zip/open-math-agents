import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2
-- Credit: @khaledyusuf44

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1

-- The base U^4 inverse-theorem case.
def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → 2 * 5 * A.card ≤ (2 * 5 - 1) * N →
      Nat.Prime p → 5 * N < p → p ≤ 2 * 5 * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (((A.card : ℝ) / (N : ℝ)) ^ 5 / (128 * (5 : ℝ) ^ 4)) ^ (2 ^ (5 - 1)) * (p : ℝ) ^ 5 ≤
        ∑ x : ZMod p, ∑ h : Fin (5 - 1) → ZMod p, ∏ ω : Fin (5 - 1) → Bool,
          ((if (x + ∑ j : Fin (5 - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            ((A.card : ℝ) / (N : ℝ)) *
              (if (x + ∑ j : Fin (5 - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

-- Higher uniformities, where k is at least six.
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card → 2 * k * A.card ≤ (2 * k - 1) * N →
        Nat.Prime p → k * N < p → p ≤ 2 * k * N →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (((A.card : ℝ) / (N : ℝ)) ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
            ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2.H2 := by
  intro h5 hge6 k hk
  by_cases h : k = 5
  · subst k
    exact h5
  · exact hge6 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1
