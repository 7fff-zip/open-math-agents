import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R3

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2 := by
  intro hinv hcore c hcodd hc2
  obtain ⟨B, hcore⟩ := hcore c hcodd hc2
  refine ⟨B, ?_⟩
  intro a S b u ha hx1 hx2 hS heq
  exact hcore a S ha hx1 hx2 hS heq (hinv c a S hcodd ha hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R3
