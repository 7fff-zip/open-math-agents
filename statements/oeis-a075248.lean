import Mathlib

/-
# A075248: Sierpiński conjecture on 5/n

The OEIS sequence A075248 counts the integer solutions (x, y, z) of
5 / n = 1 / x + 1 / y + 1 / z with 0 < x < y < z.

Sierpiński's conjecture states that for every positive integer n >= 2 the
equation 5 / n = 1 / x + 1 / y + 1 / z has a solution in positive integers
x, y, z, without the additional requirement 0 < x < y < z. Clearing
denominators gives the equivalent Diophantine equation
5 * x * y * z = n * (x * y + y * z + z * x).

Numerically, the published counts for n = 2..1000 (b-file b075248.txt) are
reproduced exactly, and solutions exist for every n up to 10^6.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a075248

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        5 * x * y * z = n * (x * y + y * z + z * x) := by
  sorry

end OMA.S_oeis_a075248
