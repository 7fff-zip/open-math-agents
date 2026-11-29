import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1

/-! The odd part of the repeated prime's divisor-sum factor has only primes that are one modulo three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (u e : ℕ) (S : Finset ℕ), Even e → 0 < e →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17) →
    (∃! q, q ∈ S ∧ 3 ∣ 1 + q) →
    (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → ¬ p ∣ 1 + 17 ^ e

def H2 : Prop :=
  ∃ A : ℕ, ∀ (u e : ℕ) (S : Finset ℕ), Odd u → ¬ 3 ∣ u → 0 < e → 128 ∣ e →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17) →
    3 ∈ S → (∃! q, q ∈ S ∧ 3 ∣ 1 + q) → (∀ q ∈ S, ¬ 9 ∣ 1 + q) →
    (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → ¬ p ∣ 1 + 17 ^ e) →
    4 * u ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1.H2 := by
  intro hKernel hBound
  obtain ⟨A, hA⟩ := hBound
  refine ⟨A, ?_⟩
  intro u e S hu hu3 he h128 hS h3 hUnique hNine hBalance
  have hEven : Even e := by
    obtain ⟨k, hk⟩ := h128
    exact ⟨64 * k, by omega⟩
  exact hA u e S hu hu3 he h128 hS h3 hUnique hNine hBalance
    (hKernel u e S hEven he hS hUnique hBalance)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1_H2_R1
