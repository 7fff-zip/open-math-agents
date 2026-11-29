import Mathlib

/-!
# OEIS A382131: Complement of A381767

Source: https://oeis.org/A382131
Credit: Sudharsan Rajendiran

A381767(n) = `⌈n^(n/(n-1))⌉` for `n ≥ 2`, with A381767(1) = 1. A382131 lists, in increasing order,
the positive integers that are not terms of A381767 (offset 1): 2, 3, 5, 15, 46, 136, ...
Mike Sheppard conjectured (Mar 2025) that `a(n) ~ e^(n-1)`.

Conventions: `a n = Nat.nth IsTerm (n - 1)`, so `a 1` is the least term; the asymptotic is
`Asymptotics.IsEquivalent` along `n → ∞` in `ℝ`.
-/

namespace OMA.S_oeis_a382131

/-- `m` is a term of A381767: `m = 1` or `m = ⌈n^(n/(n-1))⌉` for some `n ≥ 2`. -/
def InA381767 (m : ℕ) : Prop :=
  m = 1 ∨ ∃ n : ℕ, 2 ≤ n ∧ m = ⌈(n : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1))⌉₊

/-- `m` is a term of A382131: a positive integer that is not a term of A381767. -/
def IsTerm (m : ℕ) : Prop := 1 ≤ m ∧ ¬ InA381767 m

/-- A382131(n), with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp ((n : ℝ) - 1)) := by
  sorry

end OMA.S_oeis_a382131
