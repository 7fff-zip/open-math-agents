import Mathlib

/-!
# Minimal model of `y² = x³ - x - n`

Source: https://mathoverflow.net/questions/383083 (Milo Moses, CC BY-SA 4.0)

Question. Does it hold that `E : y² = x³ - x - n` is a minimal model for any choice of `n`?
(Sage confirms minimality for every `n ≤ 20000`.)

`main` answers yes: for every integer `n` the Weierstrass equation `y² = x³ - x - n` is a global
minimal model over `ℤ`.

Translation choices:
* `E n` is the Weierstrass curve over `ℚ` with `a₁ = a₂ = a₃ = 0`, `a₄ = -1`, `a₆ = -n`;
* a Weierstrass curve over `ℚ` is *integral* if it is the image of a Weierstrass curve over `ℤ`
  (all coefficients are integers);
* `IsGlobalMinimal W`: `W` is integral and no admissible change of coordinates
  `(u, r, s, t)` over `ℚ` (Mathlib's `WeierstrassCurve.VariableChange`, acting by `•`) carries it
  to an integral model with discriminant of smaller absolute value. This is the usual notion of a
  (global) minimal model over `ℤ`, i.e. `|Δ|` is minimal among integral models of the curve.
-/

namespace OMA.S_mo_383083

/-- The Weierstrass curve `y² = x³ - x - n` over `ℚ`. -/
def E (n : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, -(n : ℚ)⟩

/-- A Weierstrass curve over `ℚ` has integer coefficients. -/
def IsIntegral (W : WeierstrassCurve ℚ) : Prop :=
  ∃ W₀ : WeierstrassCurve ℤ, W₀.map (Int.castRingHom ℚ) = W

/-- Global minimal model over `ℤ`: integral, and every integral model obtained by a rational
change of coordinates has discriminant of absolute value at least `|Δ|`. -/
def IsGlobalMinimal (W : WeierstrassCurve ℚ) : Prop :=
  IsIntegral W ∧
    ∀ C : WeierstrassCurve.VariableChange ℚ, IsIntegral (C • W) → |W.Δ| ≤ |(C • W).Δ|

theorem main : ∀ n : ℤ, IsGlobalMinimal (E n) := by
  sorry

end OMA.S_mo_383083
