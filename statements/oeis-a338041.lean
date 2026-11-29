import Mathlib

/-!
# OEIS A338041

Draw n rays from each of two distinct points in the plane; a(n) is the number of regions thus created.

Conjecture (Stefano Spezia, after Lars Blomberg; proved by Sela Fried, Sep 21 2025):
`a(n) = (n^2 + 8*n - 5)/4` for n odd, `(n^2 + 2*n)/4` for n even.
-/

namespace OMA.S_oeis_a338041

/-- Closed form: `a(n) = (n^2 + 8*n - 5)/4` for odd n, `(n^2 + 2*n)/4` for even n. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then (n ^ 2 + 8 * n - 5) / 4 else (n ^ 2 + 2 * n) / 4

theorem main : ∀ n : ℕ, 0 < n →
    a n = if n % 2 = 1 then (n ^ 2 + 8 * n - 5) / 4 else (n ^ 2 + 2 * n) / 4 := by
  sorry

end OMA.S_oeis_a338041
