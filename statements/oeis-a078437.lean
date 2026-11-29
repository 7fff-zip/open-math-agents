import Mathlib

/-!
# OEIS A078437: Decimal expansion of the alternating sum of reciprocals of primes

Source: https://oeis.org/A078437
Credit: Sudharsan Rajendiran

A078437 is the decimal expansion of `c = ∑_{j ≥ 1} (-1)^(j+1)/prime(j) = 1/2 - 1/3 + 1/5 - ...
= 0.26960635197167...`, with offset 0, so the listed terms `2, 6, 9, 6, 0, 6, 3, 5, 1, 9, 7, 1, 6, 7`
are `a(0), ..., a(13)`, the first 14 digits after the decimal point. Simon Cavegn (Apr 18 2026)
conjectured the next values `a(14), ..., a(18) = 4, 5, 9, 4, 8`, i.e. that digits 15 to 19 after the
decimal point are `45948`. We state this.

Conventions: the series is only conditionally convergent, so `c` is characterized as the limit of
the partial sums `∑_{j < k} (-1)^j / p_j` (with `p_j = Nat.nth Nat.Prime j`, so `p_0 = 2`); the
digits 15 to 19 after the point are `⌊c * 10^19⌋ mod 10^5` (as an integer).
-/

namespace OMA.S_oeis_a078437

/-- The `k`-th partial sum `∑_{j < k} (-1)^j / p_j` of the alternating series of prime reciprocals. -/
noncomputable def f (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (Nat.nth Nat.Prime j : ℝ)

theorem main :
    ∀ c : ℝ, Filter.Tendsto f Filter.atTop (nhds c) → ⌊c * 10 ^ 19⌋ % 100000 = 45948 := by
  sorry

end OMA.S_oeis_a078437
