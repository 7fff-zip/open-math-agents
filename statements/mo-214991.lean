import Mathlib

/-!
# For which rings A is A - {0} Diophantine over A?

Source: https://mathoverflow.net/questions/214991/for-which-rings-a-is-a-0-diophantine-over-a
Credit: @xor2k

The question (MathOverflow 214991) reads:
  Let A be a commutative ring. Recall that we call S a subset of A a Diophantine subset of A if
  there exists a polynomial P(t;x_1,...,x_n) with coefficients in A such that:
    t_0 in S <=> P(t_0;x_1,...,x_n)=0 has a solution in A.
  My question: Is A-{0} always Diophantine over A? And the follow-up: If not, for which A do we
  have a positive answer?

What is stated: the first question, as the claim that for every commutative ring A the set of
nonzero elements of A is a Diophantine subset of A. The follow-up (for which A) is open-ended
and is not stated.

Conventions and reading choices:
* A polynomial P(t; x_1, ..., x_n) with coefficients in A is an element of
  `MvPolynomial (Fin (n + 1)) A`; the variable `0` plays the role of t and the variables
  `1, ..., n` the roles of x_1, ..., x_n. The number n of auxiliary variables is arbitrary
  (n = 0 is allowed).
* P(t_0; x) = 0 has a solution in A: there is `x : Fin n → A` with
  `MvPolynomial.eval (Fin.cons t_0 x) P = 0`.
* Always is read as for every commutative ring A; rings are taken in `Type` (the universe of
  ℤ, ℚ, ℝ, ...). The statement places no further restriction on A (it need not be a domain).
-/

namespace OMA.S_mo_214991

/-- `S` is a Diophantine subset of the commutative ring `A`: there are `n` and a polynomial
`P(t; x_1, ..., x_n)` over `A` such that `t ∈ S` iff `P(t; x) = 0` has a solution `x ∈ A^n`. -/
def IsDiophantine (A : Type*) [CommRing A] (S : Set A) : Prop :=
  ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) A,
    ∀ t : A, t ∈ S ↔ ∃ x : Fin n → A, MvPolynomial.eval (Fin.cons t x) P = 0

/-- The set of nonzero elements of every commutative ring `A` is Diophantine over `A`. -/
theorem main : ∀ (A : Type) [CommRing A], IsDiophantine A {t : A | t ≠ 0} := by
  sorry

end OMA.S_mo_214991
