import OMAReductions.R_mse_1838931_R1
import Mathlib

/-! The residues of (p-3)! and (p-4)! are the unique solutions of 2q=-1 and
6q=1 modulo p. This covers safe primes and also an inverse-six family. -/
namespace OMA.R_mse_1838931_R1_H2_R1

def H1 : Prop := ∀ p q : ℕ, p.Prime → 5 < p → q.Prime → q < p →
  (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p]) → ∃ m : ℕ, 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])) →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

theorem main : H1 → H2 → OMA.R_mse_1838931_R1.H2 := by
  intro h1 h2 p hp h5 hn
  by_cases h : ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])
  · obtain ⟨q,hq,hqp,h⟩ := h
    obtain ⟨m,hm⟩ := h1 p q hp h5 hq hqp h
    exact ⟨q,m,hq,hqp,hm⟩
  · exact h2 p hp h5 hn h
end OMA.R_mse_1838931_R1_H2_R1
