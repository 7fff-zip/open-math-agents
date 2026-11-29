import Mathlib

/-!
# OEIS A090597

`a(n) = -a(n-1) + 5(a(n-2) + a(n-3)) - 2(a(n-4) + a(n-5)) - 8(a(n-6) + a(n-7))`, offset 3.

Conjecture: the recurrence holds for all n >= 10. Values for n = 0..2 are auxiliary.
-/

namespace OMA.S_oeis_a090597

/-- Terms 3..9 are listed. Each later term follows the recurrence. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 3
  | 7 => 3
  | 8 => 8
  | 9 => 12
  | (n + 10) => -a (n + 9) + 5 * (a (n + 8) + a (n + 7))
      - 2 * (a (n + 6) + a (n + 5)) - 8 * (a (n + 4) + a (n + 3))

theorem main : ∀ n : ℕ, 10 ≤ n →
    a n = -a (n - 1) + 5 * (a (n - 2) + a (n - 3))
      - 2 * (a (n - 4) + a (n - 5)) - 8 * (a (n - 6) + a (n - 7)) := by
  sorry

end OMA.S_oeis_a090597
