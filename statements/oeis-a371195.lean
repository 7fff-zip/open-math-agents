import Mathlib

/-!
# A371195: List of values q^5-q^4 as q runs through A000961 (that is, 1, primes, and prime powers).

Source: https://oeis.org/A371195

Conjecture (from the comment section of the entry):
Parekh et al. conjecture that q^5-q^4 is the number of nonsingular generalized Weierstrass
curves over the field with q elements, for q>1.

Formalization notes.
* For q > 1 in A000961 (a prime power), the field with q elements is the finite field of
  order q; every finite field has prime power order. The conjecture is therefore stated for
  every finite field F, with q = Fintype.card F (so q >= 2 automatically).
* A generalized Weierstrass curve over F is an equation
  y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 with arbitrary coefficients
  a1, a2, a3, a4, a6 in F; this is Mathlib's structure WeierstrassCurve F, whose values are
  exactly the 5-tuples of coefficients, so curves are counted as equations
  (q^5 of them in total), not up to isomorphism.
* Nonsingular means that the discriminant is nonzero, the standard criterion for a
  Weierstrass equation to be nonsingular (smooth over an algebraic closure); this is
  Mathlib's predicate WeierstrassCurve.IsElliptic (IsUnit of the discriminant, which over a
  field means discriminant nonzero).
* The count is Nat.card of the subtype of nonsingular curves; subtraction is in the natural
  numbers, which is exact since q^4 <= q^5.
-/

namespace OMA.S_oeis_a371195

/-- For every finite field F with q elements, the number of nonsingular Weierstrass curves
(equations y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 with nonzero discriminant) over F
is q^5 - q^4. -/
theorem main : ∀ (F : Type) [Field F] [Fintype F],
    Nat.card {W : WeierstrassCurve F // W.IsElliptic} = Fintype.card F ^ 5 - Fintype.card F ^ 4 := by
  sorry

end OMA.S_oeis_a371195
