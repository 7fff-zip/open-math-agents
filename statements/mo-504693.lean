import Mathlib

/-!
# Arbitrarily long runs of consecutive even noncototients

Source: https://mathoverflow.net/questions/504693
Credit: Sudharsan Rajendiran

A noncototient is a positive integer not of the form `n - φ(n)`. The question: for every `k`,
is there `x` such that every even number in `[2x + 2, 2x + 2k]` is a noncototient (that is,
are there arbitrarily long runs of consecutive even noncototients)? Runs of length `3`
(`532, 534, 536`), `5` (from `4628`) and `6` (from `22578`) are known. We state the affirmative
answer.

Conventions: `n` ranges over positive integers and `φ` is `Nat.totient`; since `φ(n) ≤ n` the
natural-number subtraction `n - φ n` is exact. `x` and `k` are natural numbers.
-/

namespace OMA.S_mo_504693

/-- `m` is a cototient: `m = n - φ(n)` for some positive integer `n`. -/
def IsCototient (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n - Nat.totient n = m

/-- For every `k` there is `x` such that every even number in `[2x + 2, 2x + 2k]` is a
noncototient. -/
theorem main : ∀ k : ℕ, ∃ x : ℕ, ∀ m : ℕ, 2 * x + 2 ≤ m → m ≤ 2 * x + 2 * k → Even m →
    ¬ IsCototient m := by
  sorry

end OMA.S_mo_504693
