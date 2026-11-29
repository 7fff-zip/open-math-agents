import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Data.Nat.Squarefree
/-!
# Signed exponential parametrization of the divisor-weight roots
Source: https://oeis.org/A374412
Credit: @NOELOO6

Mats Granvik (2024). The exponential uses the principal value of the fractional power of −1. Each exponent numerator is in the one-based interval and coprime to the odd radical. The reduced polynomial comes directly from the original periodic divisor weights. Andrei Zabolotskii identified its cyclotomic form in A374385 (2025).
-/
namespace OMA.S_oeis_a374412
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

def oddRad (n : ℕ) := ∏ p∈n.primeFactors.erase 2,p

def listed (n j : ℕ) : ℂ :=
  -(-1:ℂ)^(j+n)*Complex.exp (Real.pi*Complex.I*((j:ℂ)/oddRad n))

theorem main : ∀ n : ℕ, 0<n → ∀ z : ℂ, z∈(sourcePoly n).roots ↔
    ∃! j : ℕ, 1≤j ∧ j≤oddRad n ∧ j.Coprime (oddRad n) ∧ listed n j=z ∧
      ((j:ℚ)/oddRad n).num=j ∧ ((j:ℚ)/oddRad n).den=oddRad n := by
  sorry

end
end OMA.S_oeis_a374412
