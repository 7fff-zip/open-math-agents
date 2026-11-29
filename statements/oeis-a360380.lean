import Mathlib

/-!
# OEIS A360380: Infinitely many primes on every Wythoff diagonal

Sources: https://oeis.org/A360380, https://oeis.org/A035513,
and https://oeis.org/A191360

The row number is one-based and the column number is zero-based.
The printed array starts one column after the auxiliary value
floor(r times the golden ratio) in the formula for A035513.
-/

namespace OMA.S_oeis_a360380

def entry (r c : ℕ) : ℕ :=
  (r + Nat.sqrt (5 * r ^ 2)) / 2 * Nat.fib (c + 2) + (r - 1) * Nat.fib (c + 1)

theorem main :
    ∀ d : ℤ, {p : ℕ | p.Prime ∧ ∃ r c : ℕ,
      0 < r ∧ (c : ℤ) + 1 - r = d ∧ entry r c = p}.Infinite := by
  sorry

end OMA.S_oeis_a360380
