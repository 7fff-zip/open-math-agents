import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Second leading coefficient of the fractional iterates of exp(x)-1
Source: https://oeis.org/A381932 (Thomas Scheuerle, March 2025)
Credit: @NOELOO6

The polynomial in the iteration count is determined by all ordinary
functional iterates. The rational numerator is the signed triangle entry,
as specified by the OEIS example and its computation. A064169 has offset
one and gives the numerator minus the denominator of the nth harmonic
number. Row 2 disproves the printed index; row 20 disproves the natural
shift suggested by the initial data.
-/
namespace OMA.S_oeis_a381932
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

def E : ℚ⟦X⟧ := exp ℚ-1

def iterateExp : ℕ → ℚ⟦X⟧
  | 0 => X
  | t+1 => subst E (iterateExp t)

def represents (n : ℕ) (p : ℚ[X]) : Prop :=
  ∀ r : ℕ, p.eval (r:ℚ)=coeff (n+1) (iterateExp r)

def harmonicDifference (n : ℕ) : ℤ := (harmonic n).num-(harmonic n).den

theorem main :
    (∀ n : ℕ, ∃! p : ℚ[X], represents n p) ∧
    (∀ j : ℕ, ∀ p : ℚ[X], represents (j+1) p →
      p.coeff j= -((j+1)/(3*2^(j+1)):ℚ)*(harmonic (j+1)-1)) ∧
    (∀ p : ℚ[X], represents 2 p → |(p.coeff 1).num|=1 ∧ harmonicDifference 1=0) ∧
    (∀ p : ℚ[X], represents 20 p → |(p.coeff 19).num|=201578155 ∧
      harmonicDifference 20=40315631) := by
  sorry

end
end OMA.S_oeis_a381932
