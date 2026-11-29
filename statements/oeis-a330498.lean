import Mathlib

/-!
# OEIS A330498: expansion of the e.g.f. Sum_{k>=1} log(1 + log(1/(1 - x))^k) / k

Source: https://oeis.org/A330498
Credit: Sudharsan Rajendiran

A330498(n) is `n!` times the coefficient of `x^n` in `Sum_{k>=1} log(1 + log(1/(1 - x))^k) / k`.
Vaclav Kotesovec (Dec 2019) gives `a(n) ~ n! * c / (n * (1 - exp(-1))^n)` with `c = 0.6931...` and
conjectures `c = log(2)`. We state the conjectured asymptotic
`a(n) ~ n! * log(2) / (n * (1 - exp(-1))^n)` as `Asymptotics.IsEquivalent` over `ℝ`.

Conventions: `L = log(1/(1 - x)) = Sum_{m>=1} x^m / m` as a formal power series over `ℚ`, and
`log(1 + y) = Sum_{j>=1} (-1)^(j+1) y^j / j` for `y` with zero constant term. Since `L^k` has order
`k`, only the terms with `k ≤ n` and `j ≤ n` contribute to the coefficient of `x^n`, so we take the
finite truncation `Sum_{k=1..n} Sum_{j=1..n} (-1)^(j+1) (L^k)^j / (j k)` when computing `a(n)`.
The offset is 0, with `a(0) = 0`.
-/

namespace OMA.S_oeis_a330498

/-- The formal power series `log(1/(1 - x)) = Sum_{m>=1} x^m / m` over `ℚ`. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else 1 / (m : ℚ)

/-- The truncation of `Sum_{k>=1} log(1 + L^k) / k` that agrees with it up to the coefficient
of `x^n`. -/
noncomputable def egfTrunc (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
    PowerSeries.C ((-1 : ℚ) ^ (j + 1) / ((j : ℚ) * k)) * (L ^ k) ^ j

/-- A330498(n): `n!` times the coefficient of `x^n` in the e.g.f. -/
noncomputable def a (n : ℕ) : ℚ :=
  (Nat.factorial n : ℚ) * PowerSeries.coeff n (egfTrunc n)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((a n : ℚ) : ℝ))
      (fun n : ℕ => (Nat.factorial n : ℝ) * Real.log 2 /
        ((n : ℝ) * (1 - Real.exp (-1)) ^ n)) := by
  sorry

end OMA.S_oeis_a330498
