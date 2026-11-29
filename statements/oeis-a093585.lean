import Mathlib

/-!
# OEIS A093585: even raw moments of the area of a random inscribed triangle

Source: https://oeis.org/A093585
Credit: Sudharsan Rajendiran

A093585 gives the numerators of the even raw moments of the distribution (of the area) of a
triangle whose vertices are picked independently and uniformly at random on the unit circle;
the raw moments begin 1, 3/(2 Pi), 3/8, 35/(32 Pi), 45/128, ... Robert Israel conjectured (Jan 01
2018) that the even moments are
sqrt(3) Gamma(n + 2/3) Gamma(n + 1/3) (27/16)^n / (2 Pi (n!)^2), i.e. this is the moment of order 2n.

Conventions: the vertices are (cos a, sin a), (cos b, sin b), (cos c, sin c) with a, b, c
independent and uniform on [0, 2 Pi]; by the shoelace formula the area is
|sin(b - a) + sin(c - b) + sin(a - c)| / 2. The moment of order j is the normalized triple
integral of area^j.
-/

namespace OMA.S_oeis_a093585

/-- The area of the triangle with vertices at angles a, b, c on the unit circle. -/
noncomputable def area (a b c : ℝ) : ℝ :=
  |Real.sin (b - a) + Real.sin (c - b) + Real.sin (a - c)| / 2

/-- The raw moment of order j of the area of a uniformly random inscribed triangle. -/
noncomputable def moment (j : ℕ) : ℝ :=
  (1 / (2 * Real.pi) ^ 3) * ∫ a in (0 : ℝ)..2 * Real.pi, ∫ b in (0 : ℝ)..2 * Real.pi,
    ∫ c in (0 : ℝ)..2 * Real.pi, area a b c ^ j

theorem main : ∀ n : ℕ, moment (2 * n) =
    Real.sqrt 3 * Real.Gamma (n + 2 / 3) * Real.Gamma (n + 1 / 3) * (27 / 16 : ℝ) ^ n /
      (2 * Real.pi * ((n.factorial : ℝ)) ^ 2) := by
  sorry

end OMA.S_oeis_a093585
