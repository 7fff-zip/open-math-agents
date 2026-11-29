import Mathlib

/-!
# OEIS A219552: 1 appears infinitely often among the first differences of A219303

Source: https://oeis.org/A219552
Credit: @max-otc

Conjecture: 1 appears infinitely often in A219552, the first differences of A219303. Equivalently, there are infinitely many n with A219303(n+1) = A219303(n) + 1.
Conventions: A219303 has offset 1 and lists the positive integers x whose orbit under f(x) = floor(sqrt x) * (x - floor(sqrt x)^2) never reaches 0. The n-th term is `Nat.nth P (n-1)`. A219552(n) = A219303(n+1) - A219303(n) for n ≥ 1.
Not stated here: the remark on the average size of the terms (vague).
-/

namespace OMA.S_oeis_a219552

/-- The map x ↦ floor(sqrt x) * (x - floor(sqrt x)^2) on ℕ. -/
def f (x : ℕ) : ℕ := Nat.sqrt x * (x - Nat.sqrt x ^ 2)

/-- Positive integers whose orbit under `f` never reaches zero. -/
def P (x : ℕ) : Prop := 0 < x ∧ ∀ k : ℕ, f^[k] x ≠ 0

/-- A219303 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A219552 with offset 1: first differences of A219303. -/
noncomputable def d (n : ℕ) : ℕ := a (n + 1) - a n

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ d n = 1} := by
  sorry

end OMA.S_oeis_a219552
