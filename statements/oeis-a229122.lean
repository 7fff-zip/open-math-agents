import Mathlib

/-!
# OEIS A229122: iterations of the odd Collatz map until an odious number

Source: https://oeis.org/A229122
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

For odd `m`, let `f(m)` be the odd part of `3m + 1`. `a(n)` is the least positive number of
`f`-iterations of `2n - 1` to reach an odious number (A000069: an odd number of ones in binary),
or `0` if no such number of iterations exists (offset 1: `1, 2, 1, 1, 1, 2, 2, 2, …`; e.g.
`f(51) = 77`, `f(77) = 29` are evil and `f(29) = 11` is odious, so `a(26) = 3`). The entry states
the conjecture: this sequence is unbounded.

Conventions:
* The odd part of `x ≥ 1` is `x / 2^(v₂(x))`; `f` is applied to odd numbers only, but is defined
  on all of `ℕ`. `x` is odious when the sum of its binary digits is odd.
* Unbounded: for every `M` there is `n ≥ 1` whose term `a(n)` is a positive number `> M`, i.e.
  there is a `k > M` with `f^[k](2n - 1)` odious while `f^[j](2n - 1)` is not odious for
  `1 ≤ j < k`.
-/

namespace OMA.S_oeis_a229122

/-- The odd part of `x`. -/
def oddPart (x : ℕ) : ℕ :=
  x / 2 ^ x.factorization 2

/-- `f(m)`: the odd part of `3m + 1`. -/
def f (m : ℕ) : ℕ :=
  oddPart (3 * m + 1)

/-- `x` is odious: its binary expansion has an odd number of ones. -/
def IsOdious (x : ℕ) : Prop :=
  Odd (Nat.digits 2 x).sum

/-- The conjecture stated in the entry: the terms `a(n)` are unbounded. -/
theorem main : ∀ M : ℕ, ∃ n k : ℕ, 1 ≤ n ∧ M < k ∧ IsOdious (f^[k] (2 * n - 1)) ∧
    ∀ j, 1 ≤ j → j < k → ¬ IsOdious (f^[j] (2 * n - 1)) := by
  sorry

end OMA.S_oeis_a229122
