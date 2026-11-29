import OMAReductions.R_mse_1595838_R1
import Mathlib

/-! Fibonacci doubling and a prime-power bound for Euler's totient put every
possible collision in the short strip n < m ≤ 2n. -/
namespace OMA.R_mse_1595838_R1_H2_R1

def H1 : Prop := ∀ n m : ℕ, 8 < n → 2*n < m → (Nat.fib n).totient < (Nat.fib m).totient

def H2 : Prop := ∀ n m : ℕ, 8 < n → n < m → m ≤ 2*n → ¬ n ∣ m →
  (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1.H2 := by
  intro h1 h2 n m hn hnm hnd
  by_cases h : m ≤ 2*n
  · exact h2 n m hn hnm h hnd
  · exact (h1 n m hn (by omega)).ne
end OMA.R_mse_1595838_R1_H2_R1
