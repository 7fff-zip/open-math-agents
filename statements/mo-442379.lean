import Mathlib

/-!
# An explicit formula for the even Euler numbers

Source: https://mathoverflow.net/questions/442379

Status: known result (MathOverflow, MathCrawler, 2023-03-09). The asker quotes the formula
below for the even Euler numbers and asks for a proof or a reference.

The Euler numbers `E_n` are defined by `sech x = Σ_{n ≥ 0} E_n x^n / n!`, and the formula is
`E_{2n} = Σ_{k=1}^{n} (-1)^k / 2^(k-1) · Σ_{m=0}^{k-1} (-1)^m C(2k, m) (k - m)^(2n)`.

Conventions:
* `coshSeries` is the formal power series `Σ_{n even} X^n / n!` of `cosh` over `ℚ`, and
  `euler n = n! · [X^n] coshSeries⁻¹`, so that `Σ_n euler n · X^n / n!` is the Taylor series
  of `sech = 1 / cosh`.
* The formula is stated for `n ≥ 1`: for `n = 0` the right-hand side is the empty sum, while
  `E_0 = 1`.
-/

namespace OMA.S_mo_442379

open PowerSeries

/-- The power series of `cosh x`, `Σ_{n even} x^n / n!`, over `ℚ`. -/
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 / (n.factorial : ℚ) else 0

/-- The Euler numbers: `sech x = Σ_n euler n · x^n / n!`. -/
noncomputable def euler (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n coshSeries⁻¹

/-- The explicit formula for the even Euler numbers. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    euler (2 * n) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k / 2 ^ (k - 1) *
      ∑ m ∈ Finset.range k, (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ (2 * n) := by
  sorry

end OMA.S_mo_442379
