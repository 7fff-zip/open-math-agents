import Mathlib

/-
# OEIS A289233

Largest number of disjoint point triples from an n × n × n triangular point grid,
each triple forming a 2 × 2 × 2 triangle.

Conjecture:
a(n) = floor((n(n+1) - floor(((n+3) mod 12)/6))/6).
-/

namespace OMA.S_oeis_a289233

def a (n : ℕ) : ℕ :=
  (n * (n + 1) - ((n + 3) % 12) / 6) / 6

theorem main : ∀ n : ℕ, a n = (n * (n + 1) - ((n + 3) % 12) / 6) / 6 := by
  sorry

end OMA.S_oeis_a289233
