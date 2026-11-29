import Mathlib

/-!
# OEIS A226135: Iterations of the alternating power map to reach a single digit

Source: https://oeis.org/A226135
Credit: Sudharsan Rajendiran

Let `abcd...` be the decimal expansion of `n` and `f(n) = a^b + c^d + ...`, which ends in an exponent
or a base according as the number of digits is even or odd. A226135(n) is the number of iterations of
`f` needed to reach a number `< 10`. The entry states the conjecture that the trajectory of every
number reaches a number `< 10` (Giovanni Resta, May 28 2013, reports it verified). We state: for every
`n` there is `k` with `f^[k] n < 10`.

Conventions: digits are read from the most significant one; for an odd number of digits the last
digit enters as itself (a base with no exponent). We use `0^0 = 1` (Lean's convention); Resta notes
both conventions were checked. The definition reproduces the listed data of A226135 (checked
numerically).
-/

namespace OMA.S_oeis_a226135

/-- `a^b + c^d + ...` for a digit list `[a, b, c, d, ...]`; a final unpaired digit is added as is. -/
def pw : List ℕ → ℕ
  | a :: b :: t => a ^ b + pw t
  | [a] => a
  | [] => 0

/-- The map `f(n)` applied to the decimal digits of `n`, most significant first. -/
def f (n : ℕ) : ℕ := pw (Nat.digits 10 n).reverse

theorem main : ∀ n : ℕ, ∃ k : ℕ, f^[k] n < 10 := by
  sorry

end OMA.S_oeis_a226135
