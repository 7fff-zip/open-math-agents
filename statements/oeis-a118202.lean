import Mathlib

/-!
# OEIS A118202: inverse of A118201 (a Recamán-like sequence with distinct differences)

Source: https://oeis.org/A118202
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the inverse of A118201 (the index at which `n` occurs), or `-1` if `n` does not occur in
A118201 (offset 0: `0, 1, 4, 2, 1715, 31, 3, …`). A118201 ("smallest difference such that both
difference and number do not occur previously", `0, 1, 3, 6, 2, 7, 13, 20, 12, …`) starts at `0`;
`a(n+1) = a(n) - d` or `a(n) + d`, where `a(n+1)` must be positive and must not have occurred
previously, choosing the smallest positive `d`, not used as a difference before, for which this is
possible. The entry states the conjecture: `a(n)` is never `-1`, i.e. every nonnegative integer
occurs in A118201.

Conventions:
* When both `a(n) - d` and `a(n) + d` are admissible the step goes down (as the data show:
  `6 → 2`, `20 → 12`, …). A118201 is pinned down by `IsA118201 b`: `b 0 = 0` and each step uses
  the least admissible new difference `d ≥ 1` (an admissible `d` always exists: `b n + d` is new
  for all large `d`). Such a sequence exists and is unique.
-/

namespace OMA.S_oeis_a118202

/-- `d` is an admissible difference at step `n`: not used before, and `b n - d > 0` or `b n + d`
is a value not yet taken. -/
def Admissible (b : ℕ → ℕ) (n d : ℕ) : Prop :=
  1 ≤ d ∧ (∀ k < n, d ≠ Nat.dist (b (k + 1)) (b k)) ∧
    ((d < b n ∧ ∀ k ≤ n, b k ≠ b n - d) ∨ ∀ k ≤ n, b k ≠ b n + d)

/-- `b` is A118201. -/
def IsA118201 (b : ℕ → ℕ) : Prop :=
  b 0 = 0 ∧ ∀ n, ∃ d, IsLeast {d | Admissible b n d} d ∧
    b (n + 1) = if d < b n ∧ ∀ k ≤ n, b k ≠ b n - d then b n - d else b n + d

/-- The conjecture stated in the entry: `a(n)` is never `-1`, i.e. every nonnegative integer occurs
in A118201. -/
theorem main : ∀ b : ℕ → ℕ, IsA118201 b → ∀ m : ℕ, ∃ n, b n = m := by
  sorry

end OMA.S_oeis_a118202
