import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for zeros of polynomials with only real zeros

Source: https://mathoverflow.net/questions/44549

The question asks for a proof of the root bounds for real polynomials all of whose zeros are
real (the Laguerre–Samuelson inequality): if
`p = x^n + a x^(n-1) + b x^(n-2) + ...` has degree `n ≥ 2` and `n` real zeros counted with
multiplicity, then every zero `x` satisfies

`-a/n - (n-1)/n * √(a^2 - 2n/(n-1) * b) ≤ x ≤ -a/n + (n-1)/n * √(a^2 - 2n/(n-1) * b)`.
-/

namespace OMA.S_mo_44549

open Polynomial

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℝ[X]), p.Monic → p.natDegree = n → p.roots.card = n →
      ∀ x ∈ p.roots,
        -p.coeff (n - 1) / n - (n - 1) / n *
            Real.sqrt (p.coeff (n - 1) ^ 2 - 2 * n / (n - 1) * p.coeff (n - 2)) ≤ x ∧
        x ≤ -p.coeff (n - 1) / n + (n - 1) / n *
            Real.sqrt (p.coeff (n - 1) ^ 2 - 2 * n / (n - 1) * p.coeff (n - 2)) := by
  sorry

end OMA.S_mo_44549
