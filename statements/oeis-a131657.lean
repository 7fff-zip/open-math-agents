import Mathlib

/-!
# OEIS A131657: largest b making exp(B_n/(b A_n)) integral (Krattenthaler-Rivoal)

Source: https://oeis.org/A131657
Credit: Sudharsan Rajendiran

For `n ≥ 1` put `A_n(z) = Sum_{j≥0} (nj)!/(j!)^n z^j` and
`B_n(z) = Sum_{j≥0} (nj)!/(j!)^n z^j H_{nj}`, where `H_m = Sum_{k=1..m} 1/k`. A131657(n) is the
largest integer `b` for which `exp(B_n(z)/(b A_n(z)))` has integral coefficients.
Krattenthaler and Rivoal (2007-2009) conjecture that `a(n) = n! Xi(n)`, where `Xi(1) = 1`,
`Xi(7) = 1/140` and `Xi(n) = Product_{primes p ≤ n} p^min(2, v_p(H_n))` otherwise, `v_p` being
the `p`-adic valuation of a rational number.
We state: for every `n ≥ 1`, `n! Xi(n)` is a natural number `k` and `k` is the greatest positive
integer `b` for which `exp(B_n/(b A_n))` has integral coefficients.

Conventions: series are over `ℚ`; `A_n` has constant coefficient `1`, so `B_n/A_n` is
`B_n * invOfUnit A_n 1`. The quotient `q = B_n/(b A_n)` has constant coefficient `0`, so
`exp q` has `m`-th coefficient `Sum_{k ≤ m} [z^m] q^k / k!`. Only positive `b` are considered
(for negative `b` the series is the inverse of the one for `-b`, so integrality is the same).
-/

namespace OMA.S_oeis_a131657

/-- `A_n(z) = Sum_j (nj)!/(j!)^n z^j`. -/
noncomputable def A (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((n * j).factorial : ℚ) / ((j.factorial : ℚ) ^ n)

/-- `B_n(z) = Sum_j (nj)!/(j!)^n H_{nj} z^j`. -/
noncomputable def B (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((n * j).factorial : ℚ) / ((j.factorial : ℚ) ^ n) * harmonic (n * j)

/-- `q = B_n / (b A_n)`. -/
noncomputable def q (n b : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((b : ℚ)⁻¹) * (B n * PowerSeries.invOfUnit (A n) 1)

/-- The `m`-th coefficient of `exp (q n b)` (valid since `q n b` has constant coefficient `0`). -/
noncomputable def expCoeff (n b m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (q n b ^ k) / (k.factorial : ℚ)

/-- `exp (B_n / (b A_n))` has integral coefficients. -/
def Integral (n b : ℕ) : Prop := ∀ m : ℕ, ∃ z : ℤ, expCoeff n b m = z

/-- Krattenthaler-Rivoal `Xi(n)`. -/
noncomputable def Xi (n : ℕ) : ℚ :=
  if n = 1 then 1 else if n = 7 then 1 / 140 else
    ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      (p : ℚ) ^ (min 2 (padicValRat p (harmonic n)))

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (k : ℚ) = (n.factorial : ℚ) * Xi n ∧
      IsGreatest {b : ℕ | 0 < b ∧ Integral n b} k := by
  sorry

end OMA.S_oeis_a131657
