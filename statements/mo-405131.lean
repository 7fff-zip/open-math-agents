import Mathlib

/-!
# Questions on a cone defined by elementary symmetric functions

Source: https://mathoverflow.net/questions/405131/questions-on-a-cone-defined-by-elementary-symmetric-functions
Credit: @xor2k

The question (MathOverflow 405131) reads:
  Let $1\le k\le n$ be given integers. Define the following cone
  $$\Gamma_k=\{\lambda\in\mathbb{R}^n| S_j(\lambda)>0, j=1, ..., k\},$$
  where $S_j(\lambda)$ is the $j$th elementary symmetric function of $\lambda$.
  [...]
  Question 2. How to show that if $\lambda=(\lambda_1, \ldots, \lambda_n)\in \Gamma_k$, then
  $\frac{\partial S_k(\lambda)}{\partial \lambda_j}>0$ for any $j=1, \ldots, n$.

What is stated: only Question 2, the claim that for 1 <= k <= n and every lambda in the cone
Gamma_k, every partial derivative of S_k at lambda is positive. Question 1 (convexity of Gamma_k)
is also a precise claim but is not stated here; Question 3 asks for references and is not a
mathematical claim.

Reading choices:
* Vectors of R^n are functions `Fin n → ℝ`; the coordinates are indexed by `Fin n` (0-based).
* `S j lam` is the j-th elementary symmetric function: the sum, over all j-element sets s of
  coordinates, of the product of the `lam i` with i in s (so `S 0 lam = 1`).
* The partial derivative of S_k with respect to lambda_j at lambda is the derivative at t = lambda_j
  of the one-variable function t ↦ S_k(lambda with its j-th coordinate replaced by t), written with
  `deriv` and `Function.update`.
-/

namespace OMA.S_mo_405131

/-- The `j`-th elementary symmetric function of `lam`. -/
def S {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, lam i

/-- The cone `Γ_k = {λ ∈ ℝ^n | S_j(λ) > 0, j = 1, ..., k}`. -/
def Gamma (n k : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < S j lam}

/-- Question 2: for `λ ∈ Γ_k`, `∂S_k(λ)/∂λ_j > 0` for every `j`. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ lam ∈ Gamma n k, ∀ j : Fin n,
      0 < deriv (fun t : ℝ => S k (Function.update lam j t)) (lam j) := by
  sorry

end OMA.S_mo_405131
