import Mathlib

/-!
# OEIS A140100: greedy pairs and the tribonacci Beatty sequence

Source: https://oeis.org/A140100
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Start with `Y(0) = 0`, `X(1) = 1`, `Y(1) = 2`. For `n > 1`, choose least positive integers
`Y(n) > X(n)` such that neither `Y(n)` nor `X(n)` appear in `{Y(k), 1 ≤ k < n}` or
`{X(k), 1 ≤ k < n}`, and such that `Y(n) - X(n)` does not appear in `{Y(k) - X(k), 1 ≤ k < n}`
or `{Y(k) + X(k), 1 ≤ k < n}`; the sequence gives `X(n)` (offset 1: `1, 3, 4, 6, 7, 9, 10, 12, …`;
`Y(n)` is A140101: `2, 5, 8, 11, 13, …`). The entry compares it with
`A140098(n) = ⌊n (1 + 1/t)⌋`, a Beatty sequence for the tribonacci constant `t = 1.83928…`, and
states the conjecture: `A140100(n) - A140098(n)` is always `0` or `1`.

Conventions:
* Least is lexicographic: `X(n)` is the least positive integer not used so far (for any such
  `X(n)` a valid `Y(n)` exists), then `Y(n)` is the least admissible value `> X(n)`. The
  sequences are pinned down by `IsGreedyPair X Y`; such sequences exist and are unique.
* The tribonacci constant `t` is the real root `t > 1` of `t³ = t² + t + 1` (A058265); `main`
  quantifies over it, which determines it uniquely.
-/

namespace OMA.S_oeis_a140100

/-- The values used before step `n`: `Y(0)` and `X(k), Y(k)` for `1 ≤ k < n`. -/
def Used (X Y : ℕ → ℕ) (n m : ℕ) : Prop :=
  m = Y 0 ∨ ∃ k, 1 ≤ k ∧ k < n ∧ (m = X k ∨ m = Y k)

/-- The forbidden differences before step `n`: `Y(k) - X(k)` and `Y(k) + X(k)` for `1 ≤ k < n`. -/
def Forbidden (X Y : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ (d = Y k - X k ∨ d = Y k + X k)

/-- `(X, Y)` follow the greedy rule of A140100/A140101. -/
def IsGreedyPair (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧ ∀ n, 2 ≤ n →
    IsLeast {x : ℕ | 0 < x ∧ ¬ Used X Y n x} (X n) ∧
    IsLeast {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} (Y n)

/-- The conjecture stated in the entry: `X(n) - ⌊n (1 + 1/t)⌋` is `0` or `1` for every `n ≥ 1`. -/
theorem main : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ t : ℝ, 1 < t → t ^ 3 = t ^ 2 + t + 1 →
    ∀ n : ℕ, 1 ≤ n → (X n : ℤ) - ⌊(n : ℝ) * (1 + 1 / t)⌋ = 0 ∨
      (X n : ℤ) - ⌊(n : ℝ) * (1 + 1 / t)⌋ = 1 := by
  sorry

end OMA.S_oeis_a140100
