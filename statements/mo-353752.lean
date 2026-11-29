import Mathlib

/-!
# Triangle inequality for the function mu_E

Source: https://mathoverflow.net/questions/353752
Credit: @xor2k

The question (user429197, MathOverflow 353752, 28 February 2020) reads:
  Let E be a linear subspace of C^(n×n). Define the function mu_E : C^(n×n) → R_+ as
  mu_E(A) = 1/inf{‖X‖ : X ∈ E and det(I_n - AX) = 0}, A ∈ C^(n×n). Where ‖.‖ denotes the
  operator norm. Can anyone help me in showing that mu_E is upper semicontinuous? ...
  Also does mu_E satisfy the triangular inequality?

What is stated: only the second question, whether mu_E satisfies the triangle inequality,
mu_E(A + B) ≤ mu_E(A) + mu_E(B) for all subspaces E and all A, B (the positive claim as asked).
The first question (upper semicontinuity of mu_E) is a separate question and is not stated here;
it is settled on the page by the answer of Fedor Petrov.

Reading choices:
* n is arbitrary, E is any complex linear subspace (`Submodule ℂ`) of the n×n complex matrices.
* ‖X‖ is the operator norm induced by the Euclidean norm on C^n (the norm of
  `Matrix.toEuclideanCLM X`). Only ‖c I‖ = |c| is used for the disproof, which holds for every
  operator norm, so the choice of the underlying vector norm does not matter.
* If no X ∈ E satisfies det(I - AX) = 0, the infimum is +∞ and mu_E(A) = 0; in Lean sInf of the
  empty set is 0 and 1/0 = 0, which gives the same value 0.

Disclosure: the page has one answer (Fedor Petrov), which proves the upper semicontinuity; it does
not address the triangle inequality.
-/

namespace OMA.S_mo_353752

/-- The operator norm of an n×n complex matrix, as an operator on Euclidean C^n. -/
noncomputable def opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X‖

/-- mu_E(A) = 1 / inf {‖X‖ : X ∈ E, det(I - A X) = 0}. -/
noncomputable def mu {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1 / sInf {r : ℝ | ∃ X ∈ E, opNorm X = r ∧ (1 - A * X).det = 0}

/-- mu_E satisfies the triangle inequality. -/
theorem main : ∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A B : Matrix (Fin n) (Fin n) ℂ), mu E (A + B) ≤ mu E A + mu E B := by
  sorry

end OMA.S_mo_353752
