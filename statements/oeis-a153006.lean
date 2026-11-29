import Mathlib

/-!
# OEIS A153006: toothpick sequence from an outside corner of an infinite square

Source: https://oeis.org/A153006

Credit: @max-otc

The sequence is defined by its g.f. x*((1+x)/(1-x)) * Product_{n>=1} (1 + x^(2^n-1) + 2*x^(2^n)), offset 0.
The coefficient of x^n only involves the factors with 1 ≤ k ≤ n, so the product is truncated at k = n.
Claims: a(2^i-1) = 2^i(2^i-1)/2 for all i ≥ 0, and for every Mersenne prime p = 2^m-1,
a(p) = p(p+1)/2 (the triangular number) and a(p) is a perfect number.
-/

namespace OMA.S_oeis_a153006

open PowerSeries

/-- The power series (1+x)/(1-x) = 1 + 2x + 2x^2 + ... -/
noncomputable def ratio : PowerSeries ℕ := PowerSeries.mk fun i => if i = 0 then 1 else 2

/-- The factor 1 + x^(2^k-1) + 2 x^(2^k). -/
noncomputable def factor (k : ℕ) : PowerSeries ℕ :=
  1 + X ^ (2 ^ k - 1) + 2 * X ^ (2 ^ k)

/-- A153006(n): coefficient of x^n in x * ratio * prod_{k=1}^n factor k (truncation is exact). -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n (X * ratio * ∏ k ∈ Finset.Icc 1 n, factor k)

theorem main :
    (∀ i : ℕ, a (2 ^ i - 1) = 2 ^ i * (2 ^ i - 1) / 2) ∧
    (∀ m : ℕ, Nat.Prime (2 ^ m - 1) →
      a (2 ^ m - 1) = (2 ^ m - 1) * (2 ^ m - 1 + 1) / 2 ∧ Nat.Perfect (a (2 ^ m - 1))) := by
  sorry

end OMA.S_oeis_a153006
