import Mathlib

/-!
# MathOverflow 347798: non-pathological primes in arithmetic progressions

Source: https://mathoverflow.net/questions/347798
Credit: Sudharsan Rajendiran

A prime `p` is pathological if there is a prime `q ≠ p` such that for every `n ∈ ℕ`, `2^n - 1` is
divisible by `p` if and only if it is divisible by `q` (the smallest ones are `23, 53, 89, 157`).
Problem 2 of the question: is it true that for every natural number `a` and every square-free `b`
coprime to `a`, the arithmetic progression `a + bℕ = {a + bn : n ∈ ℕ}` contains a non-pathological
odd prime? We state the affirmative answer.

Conventions: `ℕ` contains `0` (so `a` itself belongs to `a + bℕ`); `2^n - 1` is natural-number
subtraction, which is exact since `2^n ≥ 1`; square-free is Mathlib `Squarefree` (so `b ≥ 1`).
-/

namespace OMA.S_mo_347798

/-- `p` is pathological: some prime `q ≠ p` divides exactly the same numbers `2^n - 1` as `p`. -/
def IsPathological (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ∀ n : ℕ, (p ∣ 2 ^ n - 1 ↔ q ∣ 2 ^ n - 1)

theorem main :
    ∀ a b : ℕ, Squarefree b → Nat.Coprime a b →
      ∃ n : ℕ, (a + b * n).Prime ∧ Odd (a + b * n) ∧ ¬ IsPathological (a + b * n) := by
  sorry

end OMA.S_mo_347798
