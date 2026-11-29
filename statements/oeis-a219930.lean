import Mathlib

/-!
# OEIS A219930: new lower bounds of Euler's totient

Source: https://oeis.org/A219930
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the `n` such that `φ(n)` represents a new lower bound for the `φ` function
(offset 1: `1, 3, 8, 14, 20, 36, 48, 66, …`; e.g. `φ(8) = 4` and `φ(m) ≥ 4` for all `m ≥ 8`, while
`φ(6) = 2`, so the bound `4` starts at `8`). The entry states the conjecture: if `n` is in the
sequence, then the sequence contains an infinite number of multiples of `n`.

Conventions:
* `n ≥ 1` is a lower-bound point when `φ(n) ≤ φ(m)` for all `m ≥ n`. The terms are the least
  lower-bound point for each value of `φ` attained at lower-bound points: `n` is a term when it is
  a lower-bound point and no smaller lower-bound point `k` has `φ(k) = φ(n)`. (E.g. `2` and `4`
  are lower-bound points but not terms, since `φ(1) = φ(2)` and `φ(3) = φ(4)`.)
-/

namespace OMA.S_oeis_a219930

/-- `φ(n)` is a lower bound for `φ` on `[n, ∞)`. -/
def IsLowerBoundPoint (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, n ≤ m → n.totient ≤ m.totient

/-- `n` is a term: the least lower-bound point with its value of `φ`. -/
def IsTerm (n : ℕ) : Prop :=
  IsLowerBoundPoint n ∧ ∀ k < n, IsLowerBoundPoint k → k.totient ≠ n.totient

/-- The conjecture stated in the entry: every term `n` has infinitely many multiples among the
terms. -/
theorem main : ∀ n : ℕ, IsTerm n → {m : ℕ | IsTerm m ∧ n ∣ m}.Infinite := by
  sorry

end OMA.S_oeis_a219930
