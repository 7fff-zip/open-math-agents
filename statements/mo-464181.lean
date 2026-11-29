import Mathlib

/-!
# Lipschitz continuity of eigenprojections

Source: https://mathoverflow.net/questions/464181/lipschitz-continuity-of-eigenprojections
Credit: @xor2k

The question (MathOverflow 464181) reads:
  Assume that
  A is a symmetric n x n matrix,
  H is a n x n perturbation matrix.
  Moreover let
  A = U Lambda U^T and A + H = V Sigma V^T, and
  f : R -> R be a L-Lipschitz function, extended to diagonal matrices so that
  f(D) = Diag(f(D_11) ... f(D_nn)).
  I would like to prove that there exists a universal constant C independent of n such that
    || U f(Lambda) U^T - V f(Sigma) V^T ||_2 <= C L || H ||_2
  where || . ||_2 is the Euclidean operator norm.

What is stated: exactly this claim, the existence of one constant C that works for all
dimensions n, all real symmetric A, all perturbations H, all such decompositions and all Lipschitz
functions f. The further questions of the post (does anyone know a quantitative result on the
convergence speed of eigenprojections, is there an easier way to prove the result) are requests
for references or methods and are not stated.

The claim is FALSE (the absolute value is not operator Lipschitz with a constant independent of
the dimension; T. Kato 1973, Y. Farforovskaya 1972), so the proof file is a disproof. The answer
on the page does not settle this; it only remarks that the estimate holds for f of class C^2.

Reading choices:
* Matrices are real, indexed by `Fin n`; the dimension `n` is arbitrary (also 0), and `C` is
  chosen before `n`, `A`, `H`, the decompositions, `L` and `f` (a universal constant: it does not
  depend on `f` either, since the dependence on `f` is carried by the factor `L`). The disproof
  uses only f = absolute value and L = 1, so the reading in which C may depend on f fails too.
* `A = U Lambda U^T` and `A + H = V Sigma V^T` are read as orthogonal diagonalizations: `U` and
  `V` are orthogonal matrices (`Matrix.orthogonalGroup`) and `Lambda`, `Sigma` are diagonal
  (given by the vectors `lam`, `sig` of their diagonal entries, in any order). The inequality is
  claimed for every such pair of decompositions. The existence of the decomposition of `A + H`
  forces `A + H`, hence `H`, to be symmetric; no further hypothesis is put on `H`. The hypothesis
  `A.IsSymm` is kept as in the question although it follows from the decomposition of `A`.
* `f(Lambda)` is the diagonal matrix with entries `f (lam i)`.
* `f` is `L`-Lipschitz: `LipschitzWith L f` with `L : NNReal`.
* The norm is the Euclidean (l2 to l2) operator norm, `Matrix.Norms.L2Operator`.
-/

namespace OMA.S_mo_464181

open scoped Matrix.Norms.L2Operator NNReal

/-- There is a universal constant `C` such that for every dimension `n`, every real symmetric
`A = U diag(lam) Uᵀ`, every perturbation `H` with `A + H = V diag(sig) Vᵀ` (`U`, `V` orthogonal)
and every `L`-Lipschitz `f : ℝ → ℝ`,
`‖U diag(f(lam)) Uᵀ - V diag(f(sig)) Vᵀ‖ ≤ C * L * ‖H‖` in the Euclidean operator norm. -/
theorem main :
    ∃ C : ℝ, ∀ (n : ℕ) (A H U V : Matrix (Fin n) (Fin n) ℝ) (lam sig : Fin n → ℝ)
      (L : ℝ≥0) (f : ℝ → ℝ),
      A.IsSymm →
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      A = U * Matrix.diagonal lam * U.transpose →
      A + H = V * Matrix.diagonal sig * V.transpose →
      LipschitzWith L f →
      ‖U * Matrix.diagonal (fun i => f (lam i)) * U.transpose
          - V * Matrix.diagonal (fun i => f (sig i)) * V.transpose‖ ≤ C * L * ‖H‖ := by
  sorry

end OMA.S_mo_464181
