import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R2.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1

/-- The branch in which the distinguished prime is three. -/
def H1 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    {a : ℕ | k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p}.Finite

/-- The complementary branch, with the distinguished prime not equal to three. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q ≤ j ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (q = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 q k₀ j hq hq2 hk hj hineq
  by_cases hq3 : q = 3
  · subst q
    simpa using h1 k₀ j hk hj hineq
  · exact h2 q k₀ j hq hq2 hq3 hk hj hineq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1
