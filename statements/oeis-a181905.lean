import Mathlib

/-!
# OEIS A181905: expansion of (b(q^3)^3 - b(q)^3)/9, b the cubic AGM theta function

Source: https://oeis.org/A181905
Credit: Sudharsan Rajendiran

A181905 (offset 1) is the expansion of `(b(q^3)^3 - b(q)^3)/9` in powers of `q`, where
`b(q) = eta(q)^3/eta(q^3) = Product_{k>=1} (1 - q^k)^3/(1 - q^(3k))` is a cubic AGM theta function.
Andrew Howroyd conjectured (Aug 05 2018) that `a` is multiplicative with `a(3^e) = 0`,
`a(p^e) = ((p^2)^(e+1) - 1)/(p^2 - 1)` for `p == 1 (mod 3)` and
`a(p^e) = (1 - (-p^2)^(e+1))/(p^2 + 1)` for `p == 2 (mod 3)`.

Conventions: the infinite products are handled coefficientwise. `bTrunc N d` is the finite product
`Product_{k=1..N} (1 - q^(dk))^3 (1 - q^(3dk))^(-1)` in `ℚ⟦q⟧` (the inverse is the power-series inverse);
factors with `k > n` are `1` modulo `q^(n+1)`, so the coefficient of `q^n` of the true series equals
that of the truncation with `N = n`. Multiplicativity is stated for coprime `m, n >= 1`, together with
`a(1) = 1`; the prime-power values are stated over `ℚ` for `e >= 1`.
-/

namespace OMA.S_oeis_a181905

open PowerSeries

/-- `Product_{k=1..N} (1 - q^(dk))^3 / (1 - q^(3dk))`, a truncation of `b(q^d)`. -/
noncomputable def bTrunc (N d : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - X ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹

/-- A181905(n): the coefficient of `q^n` in `(b(q^3)^3 - b(q)^3)/9`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (bTrunc n 3 ^ 3 - bTrunc n 1 ^ 3) / 9

theorem main :
    a 1 = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n) ∧
      (∀ e : ℕ, 1 ≤ e → a (3 ^ e) = 0) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 1 → 1 ≤ e →
        a (p ^ e) = (((p : ℚ) ^ 2) ^ (e + 1) - 1) / ((p : ℚ) ^ 2 - 1)) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 2 → 1 ≤ e →
        a (p ^ e) = (1 - (-(p : ℚ) ^ 2) ^ (e + 1)) / ((p : ℚ) ^ 2 + 1)) := by
  sorry

end OMA.S_oeis_a181905
