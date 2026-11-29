import Mathlib

/-!
# OEIS A175799: Israel's conjecture on nonzero discriminant of the pi-digit polynomials

Source: https://oeis.org/A175799
Credit: @max-otc

Claim (Robert Israel's conjecture): P(n,x) = sum_{k=0..n} d(k) x^k, where d(k) is the k-th decimal digit
of Pi (d(0)=3, d(1)=1, ...), has nonzero discriminant for all n >= 1.
Conventions: d k = floor(Pi * 10^k) mod 10; P n has coefficient d k at x^k for k = 0..n (this matches
Israel's remark that d(n)=0 gives P(n,x)=P(n-1,x)). Nonzero discriminant is stated as
`Polynomial.Separable` over ℚ.
Not stated here: the proved remarks (a(n)=a(n-1) when d(n)=0, parity of a(n)) and the record values.
-/

namespace OMA.S_oeis_a175799

open Polynomial

/-- The k-th decimal digit of Pi (k = 0 gives 3). -/
noncomputable def d (k : ℕ) : ℕ := ⌊Real.pi * 10 ^ k⌋₊ % 10

/-- The polynomial P(n,x) = sum_{k=0..n} d(k) x^k over ℚ. -/
noncomputable def P (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (d k : ℚ) * X ^ k

theorem main : ∀ n : ℕ, 1 ≤ n → (P n).Separable := by
  sorry

end OMA.S_oeis_a175799
