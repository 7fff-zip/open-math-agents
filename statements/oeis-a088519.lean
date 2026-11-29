import Mathlib

/-!
# OEIS A088519: 2-Golomb's sequence G(n,2)

Source: https://oeis.org/A088519
Credit: Sudharsan Rajendiran

A088519 is the earliest positive increasing sequence starting with (1, 2) such that the length of
the n-th run equals the n-th partial sum. Equivalently (alternative definition in the entry), with
`A(n) = a(1) + ... + a(n)` and `B(n) = A(1) + ... + A(n)`, we have `a(1) = 1`, `a(2) = 2` and
`a(m) = n` for `B(n-1) < m ≤ B(n)`. The entry states that `a(n)` is asymptotic to
`c n^(sqrt 2 - 1)` with `c = (2 + sqrt 2)^(1/(2 + sqrt 2))`, and conjectures the sharper
statement `a(n) = c n^(sqrt 2 - 1) + O(1)`.

Conventions: offset 1; a sequence is `a : ℕ → ℕ` whose value at `0` is ignored. We use the
alternative definition as a characterization (it determines `a(m)` for every `m ≥ 1` uniquely, by
induction on the runs), and state the conjecture for every `a` satisfying it. `O(1)` is
`Asymptotics.IsBigO Filter.atTop _ (fun _ => 1)` over `ℝ`.
-/

namespace OMA.S_oeis_a088519

/-- Partial sums `A(n) = a(1) + ... + a(n)`. -/
def A (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, a i

/-- Second partial sums `B(n) = A(1) + ... + A(n)`. -/
def B (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, A a j

/-- The defining property of A088519: `a(1) = 1`, `a(2) = 2`, and the n-th run (positions
`B(n-1) < m ≤ B(n)`) consists of the value `n`. -/
def IsGolomb2 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n m : ℕ, 1 ≤ n → B a (n - 1) < m → m ≤ B a n → a m = n

/-- The constant `c = (2 + sqrt 2)^(1/(2 + sqrt 2))`. -/
noncomputable def c : ℝ := (2 + Real.sqrt 2) ^ (1 / (2 + Real.sqrt 2))

theorem main :
    ∀ a : ℕ → ℕ, IsGolomb2 a →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (a n : ℝ) - c * (n : ℝ) ^ (Real.sqrt 2 - 1)) (fun _ : ℕ => (1 : ℝ)) := by
  sorry

end OMA.S_oeis_a088519
