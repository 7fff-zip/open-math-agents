import Mathlib

/-!
# Logarithmic root discriminant of integer polynomials versus log of degree and ℓ¹ norm

Source: https://mathoverflow.net/questions/311632

Credit: @max-otc

Claim: there is an absolute constant C such that for every nonzero P in Z[X] of degree D ≥ 1 with no
multiple complex roots, |d(P) - log D| ≤ C * log (ℓ¹(P)), where d(P) = (1/D) log |Disc P| and ℓ¹(P) is the
sum of absolute values of the coefficients. The O-statement is read as a two-sided bound with an absolute constant.
Convention: |Disc P| is defined as |lead|^(2D-2) times the product of |a-b| over ordered pairs of distinct complex roots a, b.
Not stated here: the remarks about Mahler's inequality and cyclotomic examples.
-/

namespace OMA.S_mo_311632

open Polynomial

/-- Absolute value of the discriminant of an integer polynomial, computed from its complex roots. -/
noncomputable def absDisc (P : ℤ[X]) : ℝ :=
  |(P.leadingCoeff : ℝ)| ^ (2 * P.natDegree - 2) *
    ∏ p ∈ ((P.map (Int.castRingHom ℂ)).roots.toFinset ×ˢ
      (P.map (Int.castRingHom ℂ)).roots.toFinset).filter (fun p => p.1 ≠ p.2), ‖p.1 - p.2‖

/-- Logarithmic root discriminant d(P) = (1/D) log |Disc P|. -/
noncomputable def d (P : ℤ[X]) : ℝ :=
  (1 / (P.natDegree : ℝ)) * Real.log (absDisc P)

/-- The ℓ¹ norm: sum of absolute values of the coefficients. -/
noncomputable def l1 (P : ℤ[X]) : ℝ :=
  ((P.support.sum (fun i => |P.coeff i|) : ℤ) : ℝ)

theorem main : ∃ C : ℝ, ∀ P : ℤ[X], P ≠ 0 → 1 ≤ P.natDegree →
    (P.map (Int.castRingHom ℂ)).roots.Nodup →
    |d P - Real.log (P.natDegree : ℝ)| ≤ C * Real.log (l1 P) := by
  sorry

end OMA.S_mo_311632
