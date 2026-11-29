import Mathlib

/-!
# OEIS A390457: a(n) = floor(k(n)^n), k(n) the decimal concatenation 1.a(2)a(3)...a(n-1)

Source: https://oeis.org/A390457
Credit: Sudharsan Rajendiran

A390457 (offset 1): `a(1) = 1`, and thereafter `a(n) = floor(k(n)^n)` where
`k(n) = a(1).a(2)a(3)...a(n-1)` is the decimal number with integer part `a(1) = 1` whose digits after
the decimal point are the concatenated decimal digits of `a(2), ..., a(n-1)` (terms 1, 1, 1, 1, 1, 1,
2, 2, ...). Jesus Pineiro Sanchez (Nov 2025) conjectures that `a(n) = floor(k^n)` where
`k = lim_{n -> oo} k(n)`. We state this conjecture: for every real `k` that is the limit of `k(n)`,
`a(n) = floor(k^n)` for all `n >= 1`.

Conventions: `st m = (C, L)` records the first `m` terms: `C` is the integer whose decimal digits are
those of `a(1), ..., a(m)` concatenated and `L` is the number of digits of `a(2), ..., a(m)`, so
`k(m+1) = C / 10^L`. Then `a(n) = floor((C/10^L)^n) = C^n / 10^(L n)` (natural division) with
`(C, L) = st (n-1)`. The value `st 0` is unused.
-/

namespace OMA.S_oeis_a390457

/-- `floor((C / 10^L)^m)` for `s = (C, L)`. -/
def nextTerm (m : ℕ) (s : ℕ × ℕ) : ℕ := s.1 ^ m / 10 ^ (s.2 * m)

/-- `st m = (C, L)`: concatenation of the first `m` terms and the number of digits after the point. -/
def st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | m + 2 =>
    ((st (m + 1)).1 * 10 ^ (Nat.digits 10 (nextTerm (m + 2) (st (m + 1)))).length +
        nextTerm (m + 2) (st (m + 1)),
      (st (m + 1)).2 + (Nat.digits 10 (nextTerm (m + 2) (st (m + 1)))).length)

/-- A390457(n) (offset 1). -/
def a (n : ℕ) : ℕ := if n ≤ 1 then 1 else nextTerm n (st (n - 1))

/-- `k(n) = a(1).a(2)...a(n-1)` as a real number (`n >= 2`). -/
noncomputable def kk (n : ℕ) : ℝ := ((st (n - 1)).1 : ℝ) / 10 ^ (st (n - 1)).2

theorem main :
    ∀ k : ℝ, Filter.Tendsto kk Filter.atTop (nhds k) →
      ∀ n : ℕ, 1 ≤ n → a n = ⌊k ^ n⌋₊ := by
  sorry

end OMA.S_oeis_a390457
