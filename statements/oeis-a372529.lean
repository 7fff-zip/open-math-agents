import Mathlib

/-!
# OEIS A372529: growth rate conjecture

Source: https://oeis.org/A372529

Credit: @max-otc

Claim: let A(x) = Sum_{n>=1} a(n) x^n satisfy A(x) * A(x^2) = A(x^3 + x^4) with a(1) = 1, which is the same as A(x) = A(x^3+x^4)/A(x^2). Then |a(n)|^(-1/n) tends to r, the positive real root of x^3 + x^2 - 1 = 0 (r = 0.75487766624669...).
Conventions: offset 1, with a 0 = 0. The functional equation is stated coefficientwise, using [x^n] A(x^3+x^4) = Sum_{3k<=n} a(k) * choose(k, n-3k). The coefficient equation determines a uniquely from a 1 = 1, so the hypothesis characterises A097-style the OEIS sequence.
Not stated here: the closed form of r with cube roots, which is just another description of the same root.
-/

namespace OMA.S_oeis_a372529

/-- Coefficientwise form of A(x) * A(x^2) = A(x^3 + x^4). -/
def SatisfiesEq (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ,
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 2 * j ≤ n), a (n - 2 * j) * a j =
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * k ≤ n),
      a k * (Nat.choose k (n - 3 * k) : ℤ)

theorem main : ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      Filter.Tendsto (fun n : ℕ => (|(a n : ℝ)|) ^ (-(1 / (n : ℝ))))
        Filter.atTop (nhds r) := by
  sorry

end OMA.S_oeis_a372529
