import OMAReductions.R_mse_1803721_R1
import Mathlib

/-! Divide away a full prime power in the exponent. If n = m p^(e+1), a
putative solution forces both p | F(m) and p² | F(mp), independently of e.
Here F(t) = 3^t+2^t+1. This in particular excludes n=3p^a for p≥128. -/
namespace OMA.R_mse_1803721_R1_H2_R1


def H1 : Prop := ∀ p m e : ℕ, p.Prime → 5 ≤ p →
  (m*p^(e+1))^2 ∣ (3^(m*p^(e+1)) + 2^(m*p^(e+1)) + 1 : ℕ) → p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬9 ∣ n → ¬IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬p ∣ n) →
  (∀ p m e : ℕ, p.Prime → 128 ≤ p → n = m*p^(e+1) → 4 < m ∧ p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)) → ¬n^2 ∣ (3^n + 2^n + 1 : ℕ)

theorem main : H1 → H2 → OMA.R_mse_1803721_R1.H2 := by
  intro h1 h2 n hn ho h9 hpow hsmall hd
  apply h2 n hn ho h9 hpow hsmall _ hd
  intro p m e hp hlarge he
  have h := h1 p m e hp (by omega) (he ▸ hd)
  refine ⟨?_,h⟩
  by_contra! hh
  have hf : 0 < (3^m + 2^m + 1 : ℕ) ∧ (3^m + 2^m + 1 : ℕ) < 128 := by interval_cases m <;> decide
  have := Nat.le_of_dvd hf.1 h.1; omega
end OMA.R_mse_1803721_R1_H2_R1
