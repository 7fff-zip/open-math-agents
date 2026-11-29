import Mathlib

/-!
# OEIS A396889: polynomials with small coefficients that are prime at 1, ..., n

Source: https://oeis.org/A396889
Credit: Sudharsan Rajendiran

A396889(n) is the number of polynomials f(x) of degree <= n with f(0) = 1 and coefficients in
{0, 1, ..., n} such that f(k) is prime for all k = 1, 2, ..., n (offset 1: 1, 5, 10, 18, 53, ...).
The OEIS entry conjectures (based on heuristic probabilistic models) that a(n) ~ c * exp(gamma * n)
for some constant c > 0, where gamma is the Euler-Mascheroni constant.

Conventions: such a polynomial is `f(x) = 1 + ∑_{i < n} c_i x^(i+1)` with `c : Fin n → Fin (n+1)`
the coefficients of `x^1, ..., x^n`. The asymptotic is `Asymptotics.IsEquivalent` along `atTop`.
-/

namespace OMA.S_oeis_a396889

/-- A396889(n): the number of coefficient vectors `c : Fin n → Fin (n+1)` such that
`1 + ∑ i, c i * k^(i+1)` is prime for every `k` in `1..n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin (n + 1))).filter (fun c =>
    ∀ k ∈ Finset.Icc 1 n, (1 + ∑ i : Fin n, (c i : ℕ) * k ^ (i.val + 1)).Prime)).card

theorem main :
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Real.exp (Real.eulerMascheroniConstant * n)) := by
  sorry

end OMA.S_oeis_a396889
