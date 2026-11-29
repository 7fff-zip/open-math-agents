import Mathlib

open scoped BigOperators

/-!
# A logarithmic moment of a shifted Legendre polynomial

Source: https://mathoverflow.net/questions/331915
Credit: @marcusbuffett

Mathlib's shifted Legendre polynomial has the normalization in the question,
as given by its Rodrigues formula. Expanding both polynomial factors gives
a terminating double sum of rational terms for all the requested indices.
-/

namespace OMA.S_mo_331915

theorem main : ∀ n k : ℕ, 2 ≤ n → 0 < k →
    (∫ x in (0 : ℝ)..1,
      Polynomial.aeval x (Polynomial.shiftedLegendre n) * x ^ n *
        (1 - x) ^ k * Real.log x) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * n.choose i * (n + i).choose n *
          ((-1 : ℝ) ^ j * k.choose j) *
          (-1 / ((n + i + j + 1 : ℕ) : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_331915
