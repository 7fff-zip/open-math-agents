import Mathlib

/-!
# OEIS A256963: partial sums of A005210

Source: https://oeis.org/A256963
Credit: Sudharsan Rajendiran

A005210 is defined by `b(1) = b(2) = 1` and `b(n) = |b(n-1) + 2*b(n-2) - n|`, and
A256963(n) = b(1) + ... + b(n) (offset 1). It is conjectured (OEIS comment) that a(n) grows like
`n^2/6`; we state this as the asymptotic equivalence `a(n) ~ n^2/6`.

Conventions: `f k = b(k+1)`, so `a n = Σ_{k < n} f k`.
-/

namespace OMA.S_oeis_a256963

/-- `f k = A005210(k+1)`: `f 0 = f 1 = 1`, `f (k+2) = |f (k+1) + 2 f k - (k+3)|`. -/
def f : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (k + 2) => |f (k + 1) + 2 * f k - ((k : ℤ) + 3)|

/-- A256963(n): the sum of the first `n` terms of A005210. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, f k

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2 / 6) := by
  sorry

end OMA.S_oeis_a256963
