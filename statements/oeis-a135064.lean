import Mathlib

/-!
# OEIS A135064: Galois group A_5 and the Lucas bisection

Source: https://oeis.org/A135064
Credit: @max-otc

Claim: for positive n, the quintic x^5 - 10*n*x^2 - 24*n over ℚ has Galois group A_5 iff n is a
term of the Lucas bisection A002878 (L(2k+1): 1, 4, 11, 29, 76, ...) other than 4.
Conventions: n ≥ 1 (the OEIS offset). L(2k+1) = fib(2k) + fib(2k+2), so k = 0 gives 1 and k = 1 gives 4 (excluded).
The Galois group is `Polynomial.Gal` of the polynomial over ℚ, and 'is A_5' means a group isomorphism with `alternatingGroup (Fin 5)`.
Not stated here: recurrences or generating functions that would follow from the agreement.
-/

namespace OMA.S_oeis_a135064

open Polynomial

/-- The quintic x^5 - 10*n*x^2 - 24*n over the rationals. -/
noncomputable def quintic (n : ℕ) : ℚ[X] :=
  X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ))

theorem main : ∀ n : ℕ, 0 < n →
    (Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5)) ↔
      ∃ k : ℕ, k ≠ 1 ∧ n = Nat.fib (2 * k) + Nat.fib (2 * k + 2)) := by
  sorry

end OMA.S_oeis_a135064
