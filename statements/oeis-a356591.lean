import Mathlib

/-!
# OEIS A356591: Numbers k such that A225205(k) is in A354513

Source: https://oeis.org/A356591
Credit: Sudharsan Rajendiran

A225204(k)/A225205(k) is the `k`-th convergent (offset 0) of the continued fraction of
`sqrt(phi)`, `phi` the golden ratio, and A354513 lists the numbers `m > 0` such that
`floor((m^2+1)*phi) - 1` is a square (the characterization given in A354513). A356591 lists the
`k ≥ 0` with A225205(k) in A354513. The entry conjectures that the odd terms have relative density
`phi^(-1)` and the even terms have relative density `phi^(-2)`.

Conventions: relative density is taken within the sequence: the fraction of the terms `k ≤ N`
that are odd (resp. even) tends to `phi^(-1)` (resp. `phi^(-2)`) as `N → ∞` (these two densities
sum to `1`, and the data agree with this reading). The continued fraction is computed by the
usual iteration `x_0 = sqrt(phi)`, `x_(n+1) = 1/fract(x_n)`, partial quotients `floor(x_n)`
(A331692), and convergents by the standard recurrences.
-/

namespace OMA.S_oeis_a356591

/-- The complete quotients of the continued fraction of `sqrt(phi)`. -/
noncomputable def xs : ℕ → ℝ
  | 0 => Real.sqrt Real.goldenRatio
  | n + 1 => (Int.fract (xs n))⁻¹

/-- A331692: the partial quotients of the continued fraction of `sqrt(phi)`. -/
noncomputable def c (n : ℕ) : ℕ := (⌊xs n⌋).toNat

/-- A225204: numerators of the convergents to `sqrt(phi)`. -/
noncomputable def p : ℕ → ℕ
  | 0 => c 0
  | 1 => c 1 * c 0 + 1
  | n + 2 => c (n + 2) * p (n + 1) + p n

/-- A225205: denominators of the convergents to `sqrt(phi)`. -/
noncomputable def q : ℕ → ℕ
  | 0 => 1
  | 1 => c 1
  | n + 2 => c (n + 2) * q (n + 1) + q n

/-- Membership in A354513: `m > 0` and `floor((m^2+1)*phi) - 1` is a square. -/
def InA354513 (m : ℕ) : Prop :=
  0 < m ∧ IsSquare (⌊((m : ℝ) ^ 2 + 1) * Real.goldenRatio⌋₊ - 1)

/-- The terms of A356591: `k` such that A225205(k) is in A354513. -/
def S : Set ℕ := {k | InA354513 (q k)}

/-- Conjecture: among the terms of A356591, the odd ones have relative density `phi^(-1)` and the
even ones have relative density `phi^(-2)`. -/
theorem main :
    Filter.Tendsto
        (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
        Filter.atTop (nhds (Real.goldenRatio⁻¹)) ∧
      Filter.Tendsto
        (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
        Filter.atTop (nhds (Real.goldenRatio⁻¹ ^ 2)) := by
  sorry

end OMA.S_oeis_a356591
