import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R3

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro hinv hcore c hcodd hc2
  obtain ⟨B, hcore⟩ := hcore c hcodd hc2
  refine ⟨B, ?_⟩
  intro a S b u ha hx1 hx2 hS heq
  exact hcore a S ha hx1 hx2 hS heq (hinv c a S hcodd ha hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R3
