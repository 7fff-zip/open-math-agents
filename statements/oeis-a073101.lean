import Mathlib

/-
# A073101: Erdős–Straus conjecture

The OEIS sequence A073101 counts the integer solutions (x, y, z) of
4 / n = 1 / x + 1 / y + 1 / z with 0 < x < y < z.

In 1948 Erdős and Straus conjectured that for every positive integer n >= 2
the equation 4 / n = 1 / x + 1 / y + 1 / z has a solution in positive
integers x, y, z, without the additional requirement 0 < x < y < z.
Clearing denominators gives the equivalent Diophantine equation
4 * x * y * z = n * (x * y + y * z + z * x).

Numerically, the published counts for n = 1..1000 (b-file b073101.txt) are
reproduced exactly, and solutions exist for every n up to 10^6.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a073101

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * x * y * z = n * (x * y + y * z + z * x) := by
  sorry

end OMA.S_oeis_a073101
