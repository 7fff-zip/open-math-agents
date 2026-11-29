import Mathlib

/-!
# MathOverflow 241732: infinitely many wabbity numbers

Source: https://mathoverflow.net/questions/241732
Credit: Sudharsan Rajendiran

Define `x_1 = 1` and, for `n ≥ 2`, let `x_n` be the smallest natural number such that
`x_n + x_{n-1}` is prime and `x_n ≠ x_k` for all `k < n`. Call `n` wabbity if
`{x_1, ..., x_n} = {1, ..., n}`. The question asks whether there are infinitely many wabbity numbers;
we state that there are.

Conventions: natural numbers here are positive (with `0` allowed one would get `x_3 = 0`, contrary
to the question, where `3` is wabbity); the sequence starts `1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 13, ...`.
`terms k` is the list `[x_{k+1}, ..., x_1]` (newest first), and `x n` for `n ≥ 1` is its head for
`k = n - 1`.
-/

namespace OMA.S_mo_241732

/-- `terms k = [x_{k+1}, x_k, ..., x_1]`: the first `k + 1` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let L := terms k
    sInf {v : ℕ | 1 ≤ v ∧ v ∉ L ∧ (v + L.headD 0).Prime} :: L

/-- `x n` is the `n`-th term (`n ≥ 1`) of the greedy sequence. -/
noncomputable def x (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- `n` is wabbity: `{x_1, ..., x_n} = {1, ..., n}`. -/
def IsWabbity (n : ℕ) : Prop := 1 ≤ n ∧ (Finset.Icc 1 n).image x = Finset.Icc 1 n

theorem main : {n : ℕ | IsWabbity n}.Infinite := by
  sorry

end OMA.S_mo_241732
