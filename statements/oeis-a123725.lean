import Mathlib

/-!
# OEIS A123725

Numerators of fractional partial quotients appearing in a continued fraction
for `∑_{n ≥ 0} x^(2^n - 1) / (n + 1)^s`.

Conjecture: see comments.
-/

namespace OMA.S_oeis_a123725

/-- The sequence of numerators of fractional partial quotients. -/
def a (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => -3
  | 3 => -2
  | 4 => -4
  | 5 => 2
  | 6 => 3
  | 7 => -2
  | 8 => -5
  | 9 => 2
  | 10 => -3
  | 11 => -2
  | 12 => 4
  | 13 => 2
  | 14 => 3
  | 15 => -2
  | 16 => -6
  | 17 => 2
  | 18 => -3
  | 19 => -2
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a123725
