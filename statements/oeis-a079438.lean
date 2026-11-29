import Mathlib

/-!
# OEIS A079438

`a(0) = a(1) = 1`; for `n ≥ 2`,
`a(n) = 2 * (⌊(n + 1) / 3⌋ + if n ≥ 14 then ⌊(n - 10) / 4⌋ + ⌊(n - 14) / 8⌋ else 0)`.
-/

namespace OMA.S_oeis_a079438

def a (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    2 * ((n + 1) / 3 +
      if n ≥ 14 then (n - 10) / 4 + (n - 14) / 8 else 0)

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a079438
