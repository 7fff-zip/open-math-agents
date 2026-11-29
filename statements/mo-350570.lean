import Mathlib

/-!
# Necessary optimality condition for quadratic programming: a solution of a constrained QAP is a solution of a LP

Source: https://mathoverflow.net/questions/350570
Credit: @xor2k

The question (MathOverflow 350570) reads:
  They consider a QP:
    min_x Q(x) = c^T x + (1/2) x^T D x  s.t.  A x >= b,  x >= 0
  with no particular assumption on D (appart from symmetric). Murty argues that if x_* is a
  solution of the QP it is also solution of the following LP:
    min_x (c + x_*^T D) x  s.t.  A x >= b,  x >= 0
  [Murty's proof: for a feasible x^ and x_lambda = lambda x^ + (1 - lambda) x_*, optimality of
  x_* gives (c + x_*^T D)(x^ - x_*) >= (-lambda/2)(x^ - x_*)^T D (x^ - x_*), which, Murty
  argues, 'obviously implies' (c + x_*^T D)(x^ - x_*) >= 0.]
  It seems to be false at first sight except when the QP is concave (and D neg definite) so
  that the rightmost term of the inequality is negative. Am I missing something ?

What is stated: the claim of Murty that the question doubts, for every symmetric D (no other
assumption on D): if x_* is a solution of the QP, then x_* is a solution of the LP. (It is
true: the displayed inequality holds for every lambda in (0, 1), and letting lambda tend to 0
gives the conclusion.)

Conventions and reading choices:
* Vectors are elements of `Fin n → ℝ`, `A` is a real `m × n` matrix, `b : Fin m → ℝ`,
  `c : Fin n → ℝ`, `D` a real `n × n` matrix with `D.IsSymm` (that is `Dᵀ = D`).
* `A x >= b` and `x >= 0` are read componentwise (`Feasible A b x`); the QP and the LP have
  the same feasible set.
* A solution of a minimization problem is a global minimizer: a feasible point whose objective
  value is at most the value at every feasible point.
* `x_*^T D` is the row vector `xs ᵥ* D`, so the LP objective is `(c + xs ᵥ* D) ⬝ᵥ x`. Since
  `xs` is feasible by hypothesis, being a solution of the LP means the inequality in `main`
  for every feasible `x`.
-/

namespace OMA.S_mo_350570

open Matrix

/-- Feasible set of the QP and of the LP: `A x ≥ b` and `x ≥ 0`, componentwise. -/
def Feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j

/-- The quadratic objective `Q(x) = c^T x + (1/2) x^T D x`. -/
noncomputable def Q {n : ℕ} (c : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ (D *ᵥ x))

/-- Murty: for symmetric `D`, a solution `xs` of the QP is a solution of the LP with
objective `(c + xs^T D) x` over the same feasible set. -/
theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (D : Matrix (Fin n) (Fin n) ℝ), D.IsSymm →
      ∀ xs : Fin n → ℝ, Feasible A b xs → (∀ x, Feasible A b x → Q c D xs ≤ Q c D x) →
        ∀ x, Feasible A b x → (c + xs ᵥ* D) ⬝ᵥ xs ≤ (c + xs ᵥ* D) ⬝ᵥ x := by
  sorry

end OMA.S_mo_350570
