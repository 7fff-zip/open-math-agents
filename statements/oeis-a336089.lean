import Mathlib

/-!
# OEIS A336089: k with L(H(k,1)^2) = 2 L(H(k,1)) for continued-fraction lengths of harmonic numbers

Source: https://oeis.org/A336089
Credit: Sudharsan Rajendiran

A336089 lists the `k ≥ 1` such that `L(H(k,1)^2) = 2*L(H(k,1))`, where `L(x)` is the number of terms in the continued
fraction of `x` and `H(k,r) = Sum_{u=1..k} 1/u^r`. Benoit Cloitre conjectured (Oct 2020) that
this sequence is infinite (the case `(a,b,c,d) = (1,2,1,1)` of his more general conjecture that
`c*d*L(H(k,a)^b) = a*b*L(H(k,c)^d)` holds for infinitely many `k`). We state the infinitude of
this sequence.

Conventions: the continued fraction of a positive rational `p / q` (in lowest terms) is the list
of quotients of the Euclidean algorithm (`cf p q`, the standard expansion whose last entry exceeds 1
unless it has length one, as in Mathematica ContinuedFraction and PARI contfrac); `L x` is its length.
-/

namespace OMA.S_oeis_a336089

/-- The simple continued fraction of `p / q`: the Euclidean-algorithm quotients. -/
def cf (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | q + 1 => (p / (q + 1)) :: cf (q + 1) (p % (q + 1))
termination_by q => q
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos q)

/-- `L(x)`: the number of terms in the continued fraction of the (positive) rational `x`. -/
def L (x : ℚ) : ℕ := (cf x.num.natAbs x.den).length

/-- `H(k,r) = Sum_{u=1..k} 1/u^r`. -/
def H (k r : ℕ) : ℚ := ∑ u ∈ Finset.Icc 1 k, 1 / (u : ℚ) ^ r

theorem main : Set.Infinite {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) = 2 * L (H k 1)} := by
  sorry

end OMA.S_oeis_a336089
