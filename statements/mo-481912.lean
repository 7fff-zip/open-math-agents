import Mathlib

/-!
# Asymptotic behavior of weighted sums involving the fractional part function

Source: https://mathoverflow.net/questions/481912
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the cached full text was not
available); the posing sentences below are fully visible there.

The question (Babar, MathOverflow 481912, 6 November 2024) reads:
  based on limited computations (up to 5-6 digits), it seems that the following limit might
  equal zeta(2)/2:
  lim_{n to oo} ( zeta(2) n + log(n) - (1/n) sum_{k=1}^{n-1} (1 - k/n)^(-3) {n/k} )

What is stated: the positive claim, i.e. the sequence
  a_n = zeta(2) n + log n - (1/n) sum_{k=1}^{n-1} (1 - k/n)^(-3) {n/k}
tends to zeta(2)/2 as n tends to infinity.

Reading choices:
* n and k are natural numbers (n runs through all natural numbers; the finitely many terms
  with n = 0 or 1 do not affect the limit), and the sum runs over k = 1, ..., n - 1.
* {x} is the fractional part x - floor x (`Int.fract`), log is the natural logarithm.
* zeta(2) is written as its defining series, the sum over m >= 1 of 1/m^2.
* (1 - k/n)^(-3) is written as the inverse of (1 - k/n)^3; for 1 <= k <= n - 1 it is
  nonzero, so this is the usual value.

Disclosure: the answers on the page were not available offline (catalogue copy only), so it is
not known here whether an answer already settles it.

Numeric check (python, double precision): a_n = 0.83460, 0.82514, 0.82267 for n = 10^3,
10^4, 10^5, against zeta(2)/2 = 0.822467.
-/

namespace OMA.S_mo_481912

open Filter Topology

/-- zeta(2), the sum over m >= 1 of 1/m^2. -/
noncomputable def zeta2 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2

/-- a_n = zeta(2) n + log n - (1/n) sum_{k=1}^{n-1} (1 - k/n)^(-3) {n/k}. -/
noncomputable def a (n : ℕ) : ℝ :=
  zeta2 * n + Real.log n -
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n,
      ((1 - (k : ℝ) / n) ^ 3)⁻¹ * Int.fract ((n : ℝ) / k)

/-- The claim asked: the limit equals zeta(2)/2. -/
theorem main : Tendsto a atTop (𝓝 (zeta2 / 2)) := by
  sorry

end OMA.S_mo_481912
