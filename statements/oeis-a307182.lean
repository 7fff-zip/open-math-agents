import Mathlib

/-!
# A307182: crossing number of the n-crown graph (conjectured)

Source: https://oeis.org/A307182
Credit: @max-otc

Claim (Eric W. Weisstein, Mar 20 2026): for n ≥ 1, a(n) = n(n-2)^2(n-4)/16 for n even,
a(n) = (n-1)^2(n-3)^2/16 for n odd, and a(n) = Z(n, n-2) with
Z(m,n) = floor(n/2) floor((n-1)/2) floor(m/2) floor((m-1)/2).
Conventions: offset 1; a is defined by the OEIS closed formula (in ℤ), and all arithmetic is in ℤ
(so n-2 is not truncated and the division is floor division, which is exact in the formulas).
Not stated here: the graph-theoretic crossing number itself (the sequence is taken via its formula).
-/

namespace OMA.S_oeis_a307182

/-- A307182 via the OEIS formula
a(n) = (2*(n-4)*n*(n^2-4n+5) - (2n^2-8n+9)*(-1)^n + 9)/32. -/
def a (n : ℕ) : ℤ :=
  (2 * ((n : ℤ) - 4) * n * ((n : ℤ) ^ 2 - 4 * n + 5)
    - (2 * (n : ℤ) ^ 2 - 8 * n + 9) * (-1) ^ n + 9) / 32

/-- Zarankiewicz function Z(m,n) = floor(n/2) floor((n-1)/2) floor(m/2) floor((m-1)/2). -/
def Z (m n : ℤ) : ℤ := (n / 2) * ((n - 1) / 2) * (m / 2) * ((m - 1) / 2)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (Even n → a n = (n : ℤ) * ((n : ℤ) - 2) ^ 2 * ((n : ℤ) - 4) / 16) ∧
    (Odd n → a n = ((n : ℤ) - 1) ^ 2 * ((n : ℤ) - 3) ^ 2 / 16) ∧
    a n = Z n ((n : ℤ) - 2) := by
  sorry

end OMA.S_oeis_a307182
