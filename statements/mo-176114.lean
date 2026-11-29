import Mathlib

namespace OMA.S_mo_176114

/-- The `n × n` tridiagonal matrix `H_n = tridiag(-1, 2, -1)`. -/
def tridiagH (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if j = k then 2
    else if j.val + 1 = k.val ∨ k.val + 1 = j.val then -1
    else 0

/-- The `n × n` matrix unit `E_{ii}` with `1` at `(i, i)` and `0` elsewhere. -/
def matE (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => if j = i ∧ k = i then 1 else 0

/-- The matrix `B_n = H_n + E_{11}` (1-indexed; index `0` in `Fin n`). -/
def matB (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagH n + matE n ⟨0, by omega⟩

/-- The matrix `A_n^i = H_n - E_{11} + 2 E_{ii}`. -/
def matA (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagH n - matE n ⟨0, by omega⟩ + (2 : ℝ) • matE n i

/-- The set of real eigenvalues of a real `n × n` matrix. -/
def eigenvalueSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v}

/-- For every `n ≥ 2`, the smallest eigenvalue of `B_n = H_n + E_{11}` is
`2 - 2 cos(2π / (2n + 1))`, and for every `i` (1-indexed as `i.val + 1`) with
`2 ≤ i.val + 1` and `2 * (i.val + 1) < n` (in particular all `2 ≤ i ≤ ⌊n/4⌋`),
the smallest eigenvalue of `A_n^i = H_n - E_{11} + 2 E_{ii}` strictly exceeds
`2 - 2 cos(2π / (2n + 1))`. -/
theorem main : ∀ (n : ℕ) (hn : 2 ≤ n),
    IsLeast (eigenvalueSet (matB n hn))
      (2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) ∧
    ∀ i : Fin n, 1 ≤ i.val → 2 * (i.val + 1) < n →
      ∃ μA : ℝ, IsLeast (eigenvalueSet (matA n hn i)) μA ∧
        2 - 2 * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) < μA := by
  sorry

end OMA.S_mo_176114
