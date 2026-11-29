import Mathlib

/-!
# Radial convexity of order n versus matrix monotonicity of degree n

Source: https://arxiv.org/abs/2610.17393, Conjecture 4.10 (Czerwinska, Franco, Merino,
Towards a Characterization of Matrix Monotonicity via Radial Convexity)
Credit: @marcusbuffett

For `f : ℝ → ℝ` and Hermitian matrices, `f(A)` is the continuous functional calculus. The
function `f` is radially convex of order `n` (for the Frobenius norm and the Loewner order) when
for all positive definite `n × n` matrices `A ≤ C ≤ B` both
`‖f(C) - f(A)‖_F ≤ ‖f(B) - f(A)‖_F` and `‖f(B) - f(C)‖_F ≤ ‖f(B) - f(A)‖_F` hold. It is
matrix monotone of degree `n` when it is Loewner increasing or Loewner decreasing on positive
definite `n × n` matrices (Definition 2.15 allows either direction). The paper conjectures that
radial convexity of order `n` is equivalent to matrix monotonicity of degree `n`, and proves the
equivalence in degree `2`. The statement below asserts that the conjecture fails.
-/

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace OMA.S_arxiv_2610_17393

/-- The matrix function `f(A)` given by the continuous functional calculus. -/
def matFun {n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cfc f A

/-- The Frobenius norm: the Euclidean norm of the vector of all entries. -/
def frobeniusNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖((LinearEquiv.curry ℂ ℂ (Fin n) (Fin n)).symm.trans
    (WithLp.linearEquiv 2 ℂ (Fin n × Fin n → ℂ)).symm) A‖

/-- Radial convexity of order `n` for the Frobenius norm and the Loewner order. -/
def RadiallyConvexOrder (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ A C B : Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → C.PosDef → B.PosDef → A ≤ C → C ≤ B →
    frobeniusNorm (matFun f C - matFun f A) ≤ frobeniusNorm (matFun f B - matFun f A) ∧
      frobeniusNorm (matFun f B - matFun f C) ≤ frobeniusNorm (matFun f B - matFun f A)

/-- Matrix monotonicity of degree `n`, in either Loewner direction. -/
def MatrixMonotoneDegree (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ A B : Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → B.PosDef → A ≤ B → matFun f A ≤ matFun f B) ∨
  (∀ A B : Matrix (Fin n) (Fin n) ℂ,
    A.PosDef → B.PosDef → A ≤ B → matFun f B ≤ matFun f A)

/-- Conjecture 4.10 of arXiv:2610.17393 is false: for some order `n ≥ 1` and some `f`,
radial convexity of order `n` is not equivalent to matrix monotonicity of degree `n`. -/
theorem main : ¬ ∀ n : ℕ, 1 ≤ n → ∀ f : ℝ → ℝ,
    (RadiallyConvexOrder n f ↔ MatrixMonotoneDegree n f) := by
  sorry

end OMA.S_arxiv_2610_17393

end
