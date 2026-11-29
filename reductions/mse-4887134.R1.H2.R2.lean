import OMAReductions.R_mse_4887134_R1
import Mathlib

/-! A simultaneous periodic sieve on the exponent. If a listed congruence holds,
a prime divisor of N sees the iterated-squaring orbit of 8 miss 1 forever. -/
namespace OMA.R_mse_4887134_R1_H2_R2

def H1 : Prop := ∀ k : ℕ, 2 ^ (3*2^k) ≡ 1 [MOD 3*2^k+1] → k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → (k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89) → 2 ^ (3*2^k) ≡ 1 [MOD 3*2^k+1] → (3*2^k+1).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R1.H2 := by
  intro h1 h2 k hk h
  exact h2 k hk (h1 k h) h
end OMA.R_mse_4887134_R1_H2_R2
