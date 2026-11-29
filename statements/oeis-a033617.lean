import Mathlib

/-!
# OEIS A033617

Coordination sequence T2 for zeolite code TSC (offset 0).
Conjecture: the first 48 terms are the listed values.
-/

namespace OMA.S_oeis_a033617

/-- First 48 terms of A033617. -/
def terms : List ℕ :=
  [1, 4, 9, 17, 28, 41, 56, 73, 93, 117, 146, 180, 216, 253, 291, 329, 369, 414,
   466, 524, 586, 650, 712, 773, 836, 902, 973, 1051, 1136, 1224, 1313, 1403, 1492,
   1581, 1673, 1769, 1870, 1978, 2093, 2211, 2329, 2447, 2563, 2678, 2797, 2923,
   3057, 3198]

/-- `a(n)` is the `n`-th term, with `a(n) = 0` past the listed terms. -/
def a (n : ℕ) : ℕ := terms.getD n 0

theorem main : (List.range 48).map a = terms := by
  sorry

end OMA.S_oeis_a033617
