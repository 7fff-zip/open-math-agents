import Mathlib

/-!
# OEIS A379067: smallest missing positive number after A377091(n) has been found

Source: https://oeis.org/A379067
Credit: Sudharsan Rajendiran

A377091 is defined by `b(0) = 0` and, for `n ≥ 1`, `b(n)` is the least integer (in absolute value)
not yet in the sequence such that `|b(n-1) - b(n)|` is a square, with preference given to the positive
value in case of a tie. A379067(n) is the smallest positive integer not among `b(0), ..., b(n)`.
N. J. A. Sloane and Paolo Xausa conjectured (Feb 2025) that
`lim sup |a(n) - n/2| / sqrt(n) = 1/2`.

Conventions: the order `0, 1, -1, 2, -2, 3, -3, ...` (`z m`) encodes the choice by least absolute value
with ties going to the positive value, so `b(n)` is `z m` for the least `m` with `z m` unused and
`|b(n-1) - z m|` a square. `tab n` is the list `[b(0), ..., b(n)]`. The offset is 0. The lim sup
claim is stated in the elementary form: for every `ε > 0`, eventually
`|a(n) - n/2| / sqrt(n) ≤ 1/2 + ε`, and frequently `|a(n) - n/2| / sqrt(n) ≥ 1/2 - ε`.
-/

namespace OMA.S_oeis_a379067

/-- The enumeration `0, 1, -1, 2, -2, 3, -3, ...` of the integers. -/
def z (m : ℕ) : ℤ :=
  if m % 2 = 0 then -((m / 2 : ℕ) : ℤ) else (((m + 1) / 2 : ℕ) : ℤ)

/-- The next term of A377091 after the list `l` of earlier terms: the first integer in the order
`z` that is not in `l` and differs from the last term of `l` by a square. -/
noncomputable def next (l : List ℤ) : ℤ :=
  z (sInf {m : ℕ | z m ∉ l ∧ IsSquare (l.getLastD 0 - z m).natAbs})

/-- `tab n = [A377091(0), ..., A377091(n)]`. -/
noncomputable def tab : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => tab n ++ [next (tab n)]

/-- A379067(n): the smallest positive integer not among `A377091(0), ..., A377091(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (m : ℤ) ∉ tab n}

theorem main :
    ∀ ε : ℝ, 0 < ε →
      (∀ᶠ n : ℕ in Filter.atTop, |(a n : ℝ) - (n : ℝ) / 2| / Real.sqrt n ≤ 1 / 2 + ε) ∧
      (∃ᶠ n : ℕ in Filter.atTop, 1 / 2 - ε ≤ |(a n : ℝ) - (n : ℝ) / 2| / Real.sqrt n) := by
  sorry

end OMA.S_oeis_a379067
