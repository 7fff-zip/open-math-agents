import Mathlib

/-!
# Squarefree sums of friable integers

Source: https://mathoverflow.net/questions/510034
Credit: Sudharsan Rajendiran

A positive integer is `B`-friable (`B`-smooth) if all its prime factors are at most `B`. The
question asks for explicit finite `k`, `B` such that infinitely many squarefree numbers are the sum
of `k` many `B`-friable numbers (the edit weakens squarefree to `l`-th powerfree). We state the main
question with the affirmative answer: such `k` and `B` exist. (For instance `k = B = 2` would follow
from infinitely many squarefree `2^n + 1`.)

Conventions: a `B`-friable number is a positive integer all of whose prime factors are `<= B` (so
`1` is friable); a sum of `k` friable numbers is `∑ i : Fin k, f i` with each `f i` friable (repetitions
allowed); squarefree is `Squarefree`.
-/

namespace OMA.S_mo_510034

/-- `m` is `B`-friable: positive with all prime factors at most `B`. -/
def Friable (B m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B

/-- The numbers that are a sum of `k` many `B`-friable numbers. -/
def SumsOfFriable (k B : ℕ) : Set ℕ :=
  {n | ∃ f : Fin k → ℕ, (∀ i, Friable B (f i)) ∧ n = ∑ i, f i}

theorem main :
    ∃ k B : ℕ, {n : ℕ | Squarefree n ∧ n ∈ SumsOfFriable k B}.Infinite := by
  sorry

end OMA.S_mo_510034
