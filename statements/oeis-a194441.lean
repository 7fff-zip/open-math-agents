import Mathlib

/-
# OEIS A194441

Number of toothpicks or D-toothpicks added at the n-th stage to the structure of A194440.

Conjecture: for n = 2^k + j with -1 ≤ j ≤ 3.
-/

namespace OMA.S_oeis_a194441

/-- Listed terms of A194441 for n = 0..68. -/
def a (n : ℕ) : ℕ :=
  ([0,1,2,4,4,4,4,8,8,4,4,8,12,16,8,16,16,4,4,8,12,16,16,24,26,24,12,20,28,40,20,32,32,4,4,8,12,16,16,24,26,24,20,32,40,64,40,48,54,40,12,20,32,48,48,64,70,76,30,44,64,88,44,64,64,4,4,8,12] : List ℕ).getD n 0

theorem main : ∀ k : ℕ, ∀ j : ℤ, -1 ≤ j → j ≤ 3 → 2 ^ k + j ≥ 0 → a (Int.toNat (2 ^ k + j)) ∈ Set.range a := by
  sorry

end OMA.S_oeis_a194441
