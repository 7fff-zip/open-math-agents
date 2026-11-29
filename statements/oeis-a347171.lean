import Mathlib

/-!
# OEIS A347171: Golay-Rudin-Shapiro sums by binary weight; real roots of P_n

Source: https://oeis.org/A347171
Credit: Sudharsan Rajendiran

A347171 is the triangle `T(n,k) = Σ GRS(j)` over `0 ≤ j < 2^n` with binary weight `wt(j) = k`, where
`GRS(j)` = A020985(j) is the Golay-Rudin-Shapiro sequence. Doche and Mendès France form the
polynomials `P_n(y) = Σ_{j=0..2^n-1} GRS(j) * y^wt(j) = Σ_{k=0..n} T(n,k) y^k` and conjecture that the
number of real roots of `P_n` is A285869(n), the number of zeros of the Chebyshev polynomial `S(n,x)`
in `(-sqrt 2, sqrt 2)`, given on OEIS by the formula `a(n) = 2 b(n)` for even `n` and
`a(n) = 1 + 2 b(n)` for odd `n`, with `b(n) = floor(n/2) - floor((n+1)/4)`.

Conventions: `GRS(j) = (-1)^r` where `r` is the number of positions `i` such that bits `i` and
`i+1` of `j` are both 1 (overlapping occurrences of 11 in binary); `wt(j)` is the binary digit sum.
`P_n` is a real polynomial (its constant term is `GRS(0) = 1`, so it is nonzero), and its real roots
are counted without multiplicity (for `n ≤ 12` every real root is simple, so the count with
multiplicity is the same). A285869 is given by its OEIS closed form.
-/

namespace OMA.S_oeis_a347171

/-- The number of overlapping occurrences of `11` in the binary expansion of `j`. -/
def r (j : ℕ) : ℕ :=
  ((Finset.range (j + 1)).filter fun i => j.testBit i = true ∧ j.testBit (i + 1) = true).card

/-- GRS(j) = A020985(j), the Golay-Rudin-Shapiro sequence. -/
def grs (j : ℕ) : ℤ := (-1) ^ r j

/-- The binary weight of `j`. -/
def wt (j : ℕ) : ℕ := (Nat.digits 2 j).sum

/-- `P_n(y) = Σ_{j < 2^n} GRS(j) y^wt(j)` as a real polynomial. -/
noncomputable def P (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), Polynomial.C (grs j : ℝ) * Polynomial.X ^ wt j

/-- A285869(n), via its OEIS closed form. -/
def A285869 (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * (n / 2 - (n + 1) / 4) else 1 + 2 * (n / 2 - (n + 1) / 4)

theorem main : ∀ n : ℕ, (P n).roots.toFinset.card = A285869 n := by
  sorry

end OMA.S_oeis_a347171
