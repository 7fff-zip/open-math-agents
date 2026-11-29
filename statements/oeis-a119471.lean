import Mathlib

/-!
# OEIS A119471: the infinite composition ... o (x + x^3) o (x + x^2) o x

Source: https://oeis.org/A119471
Credit: Sudharsan Rajendiran

The g.f. `A(x) = Σ_{k ≥ 1} a(k) x^k` of A119471 is the limit of `F_n(x)`, where `F_1(x) = x` and
`F_{n+1}(x) = F_n(x) + F_n(x)^(n+1)`. The entry (Paul D. Hanna, 2006) conjectures that the radius of convergence `r`
(numerically `r = 0.3104429499...`) satisfies `A(r) = 1`; equivalently, if we set `y = r` and repeat
`y = y + y^n` as `n = 2, 3, 4, ...`, the process yields `y = 1` as a limit. We state both forms as a
conjunction: the series `Σ a(k) r^k` sums to `1`, and the iteration started at `r` tends to `1`.

Conventions: `G m = F_(m+1)` as a polynomial over `ℕ`, so `G 0 = X` and
`G (m + 1) = G m + G m ^ (m + 2)`. Since `G (m + 1) - G m = G m ^ (m + 2)` has no terms of degree
below `m + 2`, the coefficient of `x^k` is stable from `G k` on, so `a k = (G k).coeff k`
(with `a 0 = 0`). The radius of convergence is `sSup {t ≥ 0 | (a k * t ^ k)_k is bounded}`.
The iteration is `y 0 = r`, `y (m + 1) = y m + y m ^ (m + 2)`, so `y m = F_(m+1)(r)`.
-/

namespace OMA.S_oeis_a119471

open Polynomial

/-- `G m = F_(m+1)`: `G 0 = X`, `G (m + 1) = G m + G m ^ (m + 2)`. -/
noncomputable def G : ℕ → ℕ[X]
  | 0 => X
  | m + 1 => G m + G m ^ (m + 2)

/-- A119471(k): the coefficient of `x^k` in the limit `A(x)` (stable from `G k` on). -/
noncomputable def a (k : ℕ) : ℕ := (G k).coeff k

/-- The radius of convergence of `Σ a(k) x^k`. -/
noncomputable def radius : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k)}

/-- The iteration `y = y + y^n` for `n = 2, 3, ...` started at `t`: `orbit t m = F_(m+1)(t)`. -/
noncomputable def orbit (t : ℝ) : ℕ → ℝ
  | 0 => t
  | m + 1 => orbit t m + orbit t m ^ (m + 2)

theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) * radius ^ k) 1 ∧
      Filter.Tendsto (orbit radius) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a119471
