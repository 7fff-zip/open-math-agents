import Mathlib

/-!
# Positive semidefinite decomposition, Laplacian eigenvalues, and the oriented incidence matrix

Source: https://mathoverflow.net/questions/90740/positive-semidefinite-decomposition-laplacian-eigenvalues-and-the-oriented-inc
Credit: @xor2k

The question (MathOverflow 90740) reads:
  Suppose $A\in\mathbb{C}^{n\times n}$ is Hermitian and positive semidefinite with some
  decomposition $A=BB^*$, where $B=(b_{ij})\in\mathbb{C}^{n\times m}$ (not necessarily the
  Cholesky decomposition).
  Question: is there a nice relationship between the row/column sums of $B$ and the eigenvalues
  of $A$? Specifically, can we obtain lower bounds for the largest eigenvalue of $A$ with the one
  of the following forms (or similar in nature):
  (1) $\displaystyle\max_{1\leq j\leq n}\sum_{k=1}^mb_{jk}$ +
      $\displaystyle\min_{1\leq k\leq m}\sum_{j=1}^n b_{jk}$ - 1 $\leq \lambda_{\max}(A)$.
  OR
  (2) $\displaystyle\max_{1\leq j\leq n}\sum_{k=1}^m|b_{jk}|$ +
      $\displaystyle\min_{1\leq k\leq m}\sum_{j=1}^n |b_{jk}|$ - 1 $\leq \lambda_{\max}(A)$.
  Obviously $B$ would need to have some special condition in (1) to make sure these sums are
  real.

What is stated: the precise part of the question, whether (1) or (2) holds for all such `B`:
`main` is the disjunction `Bound1 ∨ Bound2`. The words (or similar in nature) and the first,
open-ended question (is there a nice relationship) are not stated. The motivating remark of the
post (for the oriented incidence matrix of a graph, (2) gives the known bound Delta + 1 <= the
largest Laplacian eigenvalue) is a premise and is not stated.

Where it is settled: the first answer on the page (score 1) refutes the bounds with `n = m` and
`B` having all entries `1/2` in the first row and `0` elsewhere: the left sides are
`n/2 + 1/2 - 1 = (n-1)/2`, while `A = B B^*` has the single nonzero entry `n/4`, so
`lambda_max(A) = n/4 < (n-1)/2` for `n >= 3`.

Conventions and reading choices:
* `B` is an `n x m` matrix, `n >= 1`, `m >= 1` (so that max and min exist); indices start at 0.
  The max over rows and the min over columns are `⨆` and `⨅` over the finite index types.
* (1) needs real sums (the post: B would need some special condition); `Bound1` is (1) for all
  REAL matrices `B` (viewed as complex matrices to form `A = B B^*`). This is the weakest
  natural reading of (1): any class of complex `B` with real row and column sums contains the
  real matrices, so refuting `Bound1` refutes (1) under each such reading.
* (2) is `Bound2`, for all complex `B`, with `|b_jk|` the complex absolute value `‖b_jk‖`.
* `lambdaMax A` is the supremum of the real eigenvalues of `A` (real numbers `μ` with
  `A v = μ v` for some nonzero `v`). For a Hermitian `A = B B^*` all eigenvalues are real and
  there are finitely many and at least one (`n >= 1`), so this is the largest eigenvalue.
-/

namespace OMA.S_mo_90740

open Matrix

/-- The largest eigenvalue of a Hermitian matrix: the supremum of its real eigenvalues. -/
noncomputable def lambdaMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {μ : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = (μ : ℂ) • v}

/-- Bound (1), for real `B`: max row sum + min column sum - 1 <= lambda_max(B B^*). -/
def Bound1 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ B : Matrix (Fin n) (Fin m) ℝ,
    (⨆ j : Fin n, ∑ k : Fin m, B j k) + (⨅ k : Fin m, ∑ j : Fin n, B j k) - 1 ≤
      lambdaMax ((B.map (fun x : ℝ => (x : ℂ))) * (B.map (fun x : ℝ => (x : ℂ)))ᴴ)

/-- Bound (2), for complex `B`: max absolute row sum + min absolute column sum - 1 <=
lambda_max(B B^*). -/
def Bound2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ B : Matrix (Fin n) (Fin m) ℂ,
    (⨆ j : Fin n, ∑ k : Fin m, ‖B j k‖) + (⨅ k : Fin m, ∑ j : Fin n, ‖B j k‖) - 1 ≤
      lambdaMax (B * Bᴴ)

/-- One of the two proposed lower bounds for the largest eigenvalue of `B B^*` holds. -/
theorem main : Bound1 ∨ Bound2 := by
  sorry

end OMA.S_mo_90740
