import Mathlib

/-!
# Limit of the powers of a block lower-triangular matrix

Source: https://mathoverflow.net/questions/111814

Question (MathOverflow 111814). I have a matrix of the form
`M = [[A, 0, 0], [B, A, 0], [C, D, A]]` where `A, B, C, D` are diagonalizable square matrices, and I
want to determine `M^∞ := lim_{n → ∞} M^n` as a function of `A, B, C, D`. In a comment the asker adds:
the matrices have real entries, and `A` has `1` as an eigenvalue while its other eigenvalues have
modulus strictly less than `1`.

`main` states the premise of the question: under these hypotheses the limit `lim M^n` exists.

Translation choices:
* The blocks are `n × n` real matrices; `M` is indexed by `Fin 3 × Fin n` (block row, row inside
  the block), with block `(a, b)` equal to `A` if `a = b`, `B` at `(1, 0)`, `C` at `(2, 0)`, `D` at
  `(2, 1)` and `0` above the diagonal.
* Diagonalizable: `X = P * diagonal d * P⁻¹` for an invertible real `P`. For `A` the diagonal
  entries `d i` are its eigenvalues; the comment's condition is that some `d i = 1` and every `d i`
  is `1` or has `|d i| < 1`. (Requiring a real diagonalization only strengthens the hypotheses.)
* The limit is taken entrywise (the product topology on matrices, equivalent to any norm).
-/

namespace OMA.S_mo_111814

open Matrix Filter Topology

/-- The block matrix `[[A, 0, 0], [B, A, 0], [C, D, A]]`. -/
def blockM {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then A p.2 q.2
    else if p.1 = 1 ∧ q.1 = 0 then B p.2 q.2
    else if p.1 = 2 ∧ q.1 = 0 then C p.2 q.2
    else if p.1 = 2 ∧ q.1 = 1 then D p.2 q.2
    else 0

/-- `X` is diagonalizable over `ℝ`. -/
def IsDiagonalizable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ ∃ d : Fin n → ℝ, X = P * diagonal d * P⁻¹

/-- `A` is diagonalizable, has eigenvalue `1`, and all its other eigenvalues have modulus `< 1`. -/
def GoodA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ ∃ d : Fin n → ℝ, A = P * diagonal d * P⁻¹ ∧
    (∃ i, d i = 1) ∧ ∀ i, d i = 1 ∨ |d i| < 1

/-- The premise of the question: under the stated hypotheses `lim_{k → ∞} M^k` exists. -/
theorem main : ∀ (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℝ), GoodA A →
    IsDiagonalizable B → IsDiagonalizable C → IsDiagonalizable D →
    ∃ L, Tendsto (fun k : ℕ => blockM A B C D ^ k) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_111814
