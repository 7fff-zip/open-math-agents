import Mathlib

/-!
# MathOverflow 275666: positive integers that are not a sum of three nonzero triangular numbers

Source: https://mathoverflow.net/questions/275666
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question quotes OEIS A002097: the numbers that are not the sum of 3 nonzero triangular numbers
are exactly 1, 2, 4, 6, 11, 20, 29, and asks for a proof.

Formalization notes:
* This formalizes the claim only for the range 1 <= n <= 200 (a finite check), not for all n; the
  full statement needs Gauss's three-triangular-number theorem.
* The k-th triangular number is `k * (k + 1) / 2` (exact in the naturals), and nonzero means
  the index k is positive.
* Claim: for 1 <= n <= 200, n is not a sum of three nonzero triangular numbers if and only if n is
  one of 1, 2, 4, 6, 11, 20, 29.
-/

namespace OMA.S_mo_275666

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 200 →
    ((¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n) ↔
      n ∈ ({1, 2, 4, 6, 11, 20, 29} : Finset ℕ)) := by sorry

end OMA.S_mo_275666
