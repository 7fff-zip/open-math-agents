import Mathlib

/-!
# A binomial relation between derivatives of x^(n-1) log F(x) and of log F(x) at x = 1

Source: https://mathoverflow.net/questions/454550 (Question 1)

For a generating function F put
a_n = (1/(n-1)!) d^n/dx^n (x^(n-1) log F(x)) at x = 1 and b_n = d^n/dx^n (log F(x)) at x = 1.
Question 1 asks whether a_n = n * sum_{i=0}^{n-1} binom(n-1, i) b_(n-i) / (n-i)! for all n >= 1.

The question says operations may be done formally without convergence issues. We take F to be a
smooth real function (all finite orders) that is positive everywhere, so that log F is smooth and
every derivative in the question is a genuine derivative. Question 2 (a combinatorial meaning) is not
a precise mathematical claim and is not formalized.
-/

namespace OMA.S_mo_454550

/-- a_n = (1/(n-1)!) times the n-th derivative of x^(n-1) log F(x) at x = 1. -/
noncomputable def a (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / ((n - 1).factorial : ℝ)) * iteratedDeriv n (fun x => x ^ (n - 1) * Real.log (F x)) 1

/-- b_n = the n-th derivative of log F(x) at x = 1. -/
noncomputable def b (F : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (fun x => Real.log (F x)) 1

theorem main : ∀ F : ℝ → ℝ, (∀ m : ℕ, ContDiff ℝ m F) → (∀ x, 0 < F x) → ∀ n : ℕ, 1 ≤ n →
    a F n = n * ∑ i ∈ Finset.range n,
      ((n - 1).choose i : ℝ) * b F (n - i) / ((n - i).factorial : ℝ) := by
  sorry

end OMA.S_mo_454550
