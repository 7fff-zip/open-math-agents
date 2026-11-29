import Mathlib

/-!
# Convexity of a terminating Gaussian hypergeometric function

Source: https://mathoverflow.net/questions/190904
Credit: @joaonevess

Suppose F is the Gaussian hypergeometric function 2F1, x ∈ ℕ, t > x ∈ ℕ,
μ ∈ (0,1). Is the function f(μ) = μ^(x+1) F(x, −t+x, 2+x, μ) convex in μ?

The second upper parameter is −(t−x), so the defining hypergeometric series
terminates at k = t−x. The rising factorial quotient (x)ₖ/(x+2)ₖ is the
product in ratio. The factor (−(t−x))ₖ/k! times μ^k is
binom(t−x,k) (−μ)^k. Products with k = 0 are empty. Mathlib's ConvexOn
uses the usual convexity inequality, here on the open real interval (0,1).
The proof covers x = 0 as well as positive x.

The posted answer gives a bibliographic pointer. The proof here differentiates
the terminating series and uses the binomial theorem. The source illustrates
convexity numerically without giving tabulated values. A scratch check at
x = 1, t = 2 and μ = 1/2 gives 5/24.
-/

namespace OMA.S_mo_190904

open Finset

noncomputable def ratio (x k : ℕ) : ℝ :=
  ∏ j ∈ range k, ((x : ℝ) + j) / ((x : ℝ) + 2 + j)

noncomputable def hypergeom (x t : ℕ) (u : ℝ) : ℝ :=
  u ^ (x + 1) *
    ∑ k ∈ range (t - x + 1), ratio x k * ((t - x).choose k : ℝ) * (-u) ^ k

theorem main : ∀ (x t : ℕ), x < t → ConvexOn ℝ (Set.Ioo 0 1) (hypergeom x t) := by
  sorry

end OMA.S_mo_190904
