import Mathlib

/-!
# A180654: three integrality conjectures for logarithmic generating functions

Source: https://oeis.org/A180654 (Paul D. Hanna, September 14, 2010).
Formalization: 7fff-zip with Codex (gpt-6-astra).

Put P(m,p) = sum_{k=0}^m binomial(m,k)^p X^k. The explicit expansion,
PARI program and listed terms in the source define the series
  1 + sum_{m>=1} (log(P(m,p))/m)^m / m!.
The source's title and compact formulas also print a factor X^m, which is
absent from that expansion and program. We use the latter reading, matching
all the listed sequence terms. The accompanying proof also proves all three
integrality claims with the extra X^m, so the discrepancy does not affect
integrality. This convention is submitted for human translation review.

`binomialSeries` specifies the finite polynomial by its coefficients.
`PowerSeries.logOf` is Mathlib's formal logarithm, and P has constant term 1.
The m=0 summand is interpreted as 1, as in the explicit expansion and program.
For m>0 the logarithm has zero constant term, so its m-th power has no
terms below degree m. Hence summing m=0,...,N gives exactly the coefficient
of X^N in the infinite formal sum. Multiplication by N! gives its EGF
coefficient. No integrality recurrence is used in these definitions.

The three conjuncts are respectively the original p=2 sequence, every
integer p>=1 (represented by a natural number), and the varying exponent
p=m of Conjecture 3. Coefficients are rational and may be negative.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section
namespace OMA.S_oeis_a180654

def binomialSeries (m p : ℕ) : PowerSeries ℚ :=
  mk fun k => if k ≤ m then (m.choose k : ℚ)^p else 0

def scaledLog (m p : ℕ) : PowerSeries ℚ :=
  C ((m:ℚ)⁻¹) * PowerSeries.logOf (binomialSeries m p)

def dividedPower (f : PowerSeries ℚ) (r : ℕ) : PowerSeries ℚ :=
  C ((r.factorial : ℚ)⁻¹) * f^r

def egfCoefficient (p : ℕ → ℕ) (N : ℕ) : ℚ :=
  (N.factorial : ℚ) * ∑ m ∈ range (N+1), coeff N (dividedPower (scaledLog m (p m)) m)

theorem main :
    (∀ N, ∃ z : ℤ, egfCoefficient (fun _ => 2) N = z) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N, ∃ z : ℤ, egfCoefficient (fun _ => p) N = z) ∧
    (∀ N, ∃ z : ℤ, egfCoefficient id N = z) := by
  sorry

end OMA.S_oeis_a180654
