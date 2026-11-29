import Mathlib

/-!
# Closure of integer valued polynomials in C^0(ℂ,ℂ)

Source: https://mathoverflow.net/questions/172991

Credit: @max-otc

Claim: the closure, in C(ℂ,ℂ) with the compact-open topology (uniform convergence on compacts), of the set of integer valued polynomials equals the set of continuous functions ℂ → ℂ taking integer values at integers.
Conventions: an integer valued polynomial is p ∈ ℂ[X] with p(n) ∈ ℤ for all n ∈ ℤ. The question is a yes/no question, stated as asked (equality of the two sets).
-/

namespace OMA.S_mo_172991

/-- Continuous functions `ℂ → ℂ` that are given by an integer valued polynomial in `ℂ[X]`. -/
def intValuedPolyFns : Set C(ℂ, ℂ) :=
  {f | ∃ p : Polynomial ℂ, (∀ n : ℤ, ∃ m : ℤ, p.eval (n : ℂ) = (m : ℂ)) ∧ ∀ z, f z = p.eval z}

/-- Continuous functions `ℂ → ℂ` taking integer values at every integer. -/
def intOnInts : Set C(ℂ, ℂ) :=
  {f | ∀ n : ℤ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)}

theorem main : closure intValuedPolyFns = intOnInts := by
  sorry

end OMA.S_mo_172991
