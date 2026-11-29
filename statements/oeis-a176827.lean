import Mathlib

/-!
# A176827: integrality and congruence for a rescaled exponential equation

Source: https://oeis.org/A176827 (Paul D. Hanna, April 2010).
Formalization: 7fff-zip with Codex (gpt-6-astra).

For each positive integer q, the source specifies the rational formal series
  F(X) = exp (sum_{k>=1} X^k F(X/q^k)^k/k),
written as F(X)=sum_{n>=0} a(n,q) X^n/q^(n(n-1)/2).
It conjectures both that all a(n,q) are integers and that a(n,q)=1 mod q.
We state both claims for every n>=0 and every positive integer q, together
with existence and uniqueness of the rational series in the source equation.

`sourceExponent` gives the coefficientwise meaning of the displayed infinite
sum. For degree n, all terms k>n vanish because of their factor X^k.
The k=0 term is zero because its rational reciprocal is zero, so the finite
sum below agrees exactly with the source's sum starting at k=1.
Its constant coefficient is zero, making Mathlib's exponential substitution
well defined. `rescale (((q:Q)^(-1))^k)` means substitution X -> X/q^k.
The power applied to this rescaled series is ordinary multiplication. `scaledCoeff` recovers the source's a(n,q).
No integrality or congruence assumption is included in these definitions.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section
namespace OMA.S_oeis_a176827

def sourceExponent (q : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => ∑ k ∈ range (n+1),
    coeff n (C ((k:ℚ)⁻¹)*X^k*(rescale (((q:ℚ)⁻¹)^k) F)^k)

def SourceEquation (q : ℕ) (F : PowerSeries ℚ) : Prop :=
  F=(exp ℚ).subst (sourceExponent q F)

def scaledCoeff (q n : ℕ) (F : PowerSeries ℚ) : ℚ :=
  (q:ℚ)^(n.choose 2)*coeff n F

theorem main : ∀ q : ℕ, 0<q →
    (∃! F : PowerSeries ℚ, SourceEquation q F) ∧
    ∀ F : PowerSeries ℚ, SourceEquation q F → ∀ n : ℕ,
      ∃ a : ℤ, scaledCoeff q n F=(a:ℚ) ∧ (q:ℤ) ∣ a-1 := by
  sorry

end OMA.S_oeis_a176827
