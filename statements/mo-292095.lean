import Mathlib

/-!
# A telescoping identity for sums of 1 / (2^k (exp(t/2^k) + 1))

The question displays the identity
  1/(2^k (e^(t/2^k) + 1)) = 1/(2^k (e^(t/2^k) - 1)) - 1/(2^(k-1) (e^(t/2^(k-1)) - 1)),
the resulting finite sum
  sum_{k=1}^{n} 1/(2^k (e^(t/2^k) + 1)) = 1/(2^n (e^(t/2^n) - 1)) - 1/(e^t - 1),
and the infinite sum  sum_{k>=1} 1/(2^k (e^(t/2^k) + 1)) = 1/t - 1/(e^t - 1).

This statement formalizes exactly those two displayed claims (the sum without the extra
factor k, which the question's note treats), for real t: the finite identity for every real
t != 0 and every n (terms indexed by k + 1 for k < n), and the convergent infinite
sum (HasSum) for every real t > 0. The deduction about zeta values in the question is not
formalized.

Source: https://mathoverflow.net/questions/292095
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_292095

theorem main :
    (∀ t : ℝ, t ≠ 0 → ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
        (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1)) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun k : ℕ => (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)))
        (1 / t - 1 / (Real.exp t - 1))) := by sorry

end OMA.S_mo_292095
