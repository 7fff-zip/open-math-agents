import Mathlib

/-!
# Chain lengths in a "balls in boxes" poset

Source: https://mathoverflow.net/questions/427623
Credit: @jarrettbranch

Given constants `c_i > 0` (`1 ≤ i ≤ k`) and `n` indistinguishable balls in `k` boxes as
`(n_1, …, n_k)`, we may move a ball from box `i` to box `j` if `c_j n_j < c_i (n_i - 1)`. *Does
there exist a constant `λ > 0` so that for any choice of `n, k, {c_i}` this process necessarily
stops after at most `λ n^2` steps?*

Conventions:
* Configurations are maps `Fin k → ℕ`; a move takes a ball from a box `i` with `n_i ≥ 1` to a box
  `j` with `c_j n_j < c_i (n_i - 1)` (this forces `j ≠ i`). The constants are real.
* A run of `L` steps is a sequence `s 0, …, s L` of configurations, each obtained from the previous
  one by a move; `n` is the number of balls of `s 0`.
* `main` states the affirmative answer: some `λ > 0` bounds every run by `L ≤ λ n^2`.
-/

namespace OMA.S_mo_427623

/-- `y` is obtained from `x` by a legal move. -/
def Move {k : ℕ} (c : Fin k → ℝ) (x y : Fin k → ℕ) : Prop :=
  ∃ i j : Fin k, 1 ≤ x i ∧ c j * x j < c i * ((x i : ℝ) - 1) ∧
    y = Function.update (Function.update x i (x i - 1)) j (x j + 1)

/-- The question of mo-427623, in the affirmative. -/
theorem main : ∃ lam : ℝ, 0 < lam ∧ ∀ (k : ℕ) (c : Fin k → ℝ), (∀ i, 0 < c i) →
    ∀ (L : ℕ) (s : ℕ → Fin k → ℕ), (∀ t < L, Move c (s t) (s (t + 1))) →
      (L : ℝ) ≤ lam * (∑ i, s 0 i : ℕ) ^ 2 := by
  sorry

end OMA.S_mo_427623
