import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Data.Nat.Squarefree
/-!
# The reduced denominator of the periodic divisor-weight series
Source: https://oeis.org/A374385
Credit: @NOELOO6

Mats Granvik (2024). Andrei Zabolotskii identified the radical cyclotomic polynomial in July 2025 and observed that conjectures 2 and 3 follow. The finite period numerator over 1−X^n is the geometric-series expression in the source. Roots are counted with their multiplicities.
-/
namespace OMA.S_oeis_a374385
open Finset Polynomial
noncomputable section

def radical (n : ℕ) := ∏ p∈n.primeFactors,p

def weight (n : ℕ) : ℤ := ∏ p∈n.primeFactors,(1-(p:ℤ))

def parity (n : ℕ) : ℤ := (-1)^n.primeFactors.card

def periodPoly (n : ℕ) : ℂ[X] :=
  ∑ j∈range n,C (weight (n.gcd (j+1)):ℂ)*X^(j+1)

def periodDen (n : ℕ) : ℂ[X] := 1-X^n

def seriesRat (n : ℕ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (periodPoly n)/algebraMap ℂ[X] (RatFunc ℂ) (periodDen n)

def sourcePoly (n : ℕ) : ℂ[X] := if n=1 then -(seriesRat n).denom else (seriesRat n).denom

theorem main : ∀ n : ℕ,0<n →
    (∀ k : ℕ,((sourcePoly n).roots.map (·^k)).sum=(parity n:ℂ)*(weight (n.gcd k):ℂ)) ∧
    (sourcePoly n).eval 1=(cyclotomic n ℂ).eval 1 ∧
    (1<n → Squarefree n → sourcePoly n=cyclotomic n ℂ) ∧
    (1<n → sourcePoly n=cyclotomic (radical n) ℂ) ∧
    (((sourcePoly n).roots.card:ℕ):ℂ)=(parity n:ℂ)*(weight n:ℂ) := by
  sorry

end
end OMA.S_oeis_a374385
