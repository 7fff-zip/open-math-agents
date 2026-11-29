import Mathlib

/-!
# OEIS A356664: Numbers k such that A225205(k) is in A354549

Source: https://oeis.org/A356664
Credit: Sudharsan Rajendiran

A225204(k)/A225205(k) is the `k`-th convergent (offset 0) of the continued fraction of
`sqrt(phi)`, `phi` the golden ratio. A354549 lists the numbers `m` such that `floor(m^2*phi)` is a
square, and A354513 lists the numbers `m > 0` such that `floor((m^2+1)*phi) - 1` is a square (the
characterization given in A354513). A356664 lists the `k ≥ 0` with A225205(k) in A354549, and
A356591 lists the `k ≥ 0` with A225205(k) in A354513. The entry conjectures that A356664 and
A356591 have the same natural density.

Conventions: the natural density of a set `U ⊆ ℕ` is the limit of `#{k ∈ U : k ≤ N} / N` as
`N → ∞`; the conjecture is stated as the existence of a common limit `d`. The continued fraction
is computed by the usual iteration `x_0 = sqrt(phi)`, `x_(n+1) = 1/fract(x_n)`, partial quotients
`floor(x_n)` (A331692), and convergents by the standard recurrences.
-/

namespace OMA.S_oeis_a356664

/-- The complete quotients of the continued fraction of `sqrt(phi)`. -/
noncomputable def xs : ℕ → ℝ
  | 0 => Real.sqrt Real.goldenRatio
  | n + 1 => (Int.fract (xs n))⁻¹

/-- A331692: the partial quotients of the continued fraction of `sqrt(phi)`. -/
noncomputable def c (n : ℕ) : ℕ := (⌊xs n⌋).toNat

/-- A225205: denominators of the convergents to `sqrt(phi)`. -/
noncomputable def q : ℕ → ℕ
  | 0 => 1
  | 1 => c 1
  | n + 2 => c (n + 2) * q (n + 1) + q n

/-- Membership in A354549: `floor(m^2*phi)` is a square. -/
def InA354549 (m : ℕ) : Prop :=
  IsSquare ⌊((m : ℝ) ^ 2) * Real.goldenRatio⌋₊

/-- Membership in A354513: `m > 0` and `floor((m^2+1)*phi) - 1` is a square. -/
def InA354513 (m : ℕ) : Prop :=
  0 < m ∧ IsSquare (⌊((m : ℝ) ^ 2 + 1) * Real.goldenRatio⌋₊ - 1)

/-- The terms of A356664: `k` such that A225205(k) is in A354549. -/
def S : Set ℕ := {k | InA354549 (q k)}

/-- The terms of A356591: `k` such that A225205(k) is in A354513. -/
def T : Set ℕ := {k | InA354513 (q k)}

/-- The proportion of `0, ..., N` (divided by `N`) lying in a set `U`. -/
noncomputable def ratio (U : Set ℕ) (N : ℕ) : ℝ :=
  ({k | k ∈ U ∧ k ≤ N}.ncard : ℝ) / N

/-- Conjecture: A356664 and A356591 have the same natural density. -/
theorem main :
    ∃ d : ℝ, Filter.Tendsto (ratio S) Filter.atTop (nhds d) ∧
      Filter.Tendsto (ratio T) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a356664
