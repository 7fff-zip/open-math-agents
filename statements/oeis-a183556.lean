import Mathlib

namespace OMA.S_oeis_a183556

open scoped BigOperators

/-- The golden ratio phi = (1 + sqrt 5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Membership in the lower Wythoff sequence A000201 (extended with 0):
    m = floor(k * phi) for some natural number k. -/
def inWL (m : ℕ) : Prop := ∃ k : ℕ, m = Nat.floor ((k : ℝ) * phi)

/-- Membership in the upper Wythoff sequence A001950 (extended with 0):
    m = floor(k * (phi + 1)) for some natural number k. -/
def inWU (m : ℕ) : Prop := ∃ k : ℕ, m = Nat.floor ((k : ℝ) * (phi + 1))

/-- Sequence A179319: the coefficient of x^m in WL(-x) * WU(x), where WL and WU are
    the characteristic generating functions of the lower and upper Wythoff sequences
    (with constant term 1). -/
noncomputable def a179319 (m : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (m + 1),
    @ite ℤ (inWL l ∧ inWU (m - l)) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0

/-- Sequence A059973: expansion of x * (1 + x - 2*x^2) / (1 - 4*x^2 - x^4),
    satisfying b(0) = 0, b(1) = 1, b(2) = 1, b(3) = 2, and b(n+4) = 4*b(n+2) + b(n). -/
def a059973 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | n + 4 => 4 * a059973 (n + 2) + a059973 n

/-- Conjecture (Paul D. Hanna, OEIS A183556):
    For every n >= 1, the first position in A179319 equal to -(2*n - 1) is
    A059973(4*n - 1) - 1, and the first position in A179319 equal to -(2*n) is
    A059973(4*n) - 1. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {m : ℕ | a179319 m = -((2 * n - 1 : ℕ) : ℤ)} (a059973 (4 * n - 1) - 1) ∧
      IsLeast {m : ℕ | a179319 m = -((2 * n : ℕ) : ℤ)} (a059973 (4 * n) - 1) := by
  sorry

end OMA.S_oeis_a183556
