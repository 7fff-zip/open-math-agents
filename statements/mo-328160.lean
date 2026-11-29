import Mathlib

/-!
# Regular semisimple elements in SL(n,q)

Source: https://mathoverflow.net/questions/328160/regular-semisimple-elements-in-sln-q
Credit: @xor2k

The question reads:
  Consider $G=GL(n,q)$. A regular semisimple element of this group, is a matrix, whose
  characterestic polynomial is square-free and same as minimal polynomial. Results show that the
  number of such matrices in $G$ is a polynomial in $q$, with degree $n^2$, and coefficient of the
  leading term being 1.
  Does similar hold, when we take $G=SL(n,q)$, that is, the number of such matrices in $G$ is
  given by a polynomial in $q$ of degree $n^2-1$, with the leading term being 1?

What is stated: the question about SL(n,q) as posed, for every size `n ≥ 1`: there is one
polynomial `P` (depending only on `n`) of degree `n^2 - 1` with leading coefficient 1 such that,
for every finite field `F` with `q` elements, the number of regular semisimple matrices in
`SL(n, F)` equals `P(q)`. The statement about GL(n,q) is background quoted from the literature and
is not stated.

Reading choices:
* Regular semisimple is taken verbatim from the question: the characteristic polynomial is
  squarefree (in `F[X]`) and equal to the minimal polynomial.
* The polynomial may have rational coefficients (the most generous reading; integer coefficients
  would be a special case), it is monic (leading term 1) and its `natDegree` is `n^2 - 1`.
* `q` ranges over all orders of finite fields, expressed by quantifying over every finite field
  `F` (in `Type`) and evaluating `P` at its cardinality; finite fields of the same order are
  isomorphic, so this is the same as asking it for `F_q` for every prime power `q`.
* Sizes `n ≥ 1` (the question is about `n × n` matrices; `n = 0` is excluded as degenerate).
-/

namespace OMA.S_mo_328160

open Polynomial

/-- A matrix is regular semisimple if its characteristic polynomial is squarefree and equal to
its minimal polynomial. -/
def IsRegularSemisimple {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  Squarefree A.charpoly ∧ minpoly F A = A.charpoly

/-- The number of regular semisimple elements of `SL(n, F)`. -/
noncomputable def numRegSS (n : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  Nat.card {A : Matrix.SpecialLinearGroup (Fin n) F //
    IsRegularSemisimple (A : Matrix (Fin n) (Fin n) F)}

/-- For every `n ≥ 1` the number of regular semisimple elements of `SL(n, q)` is given by a
polynomial in `q` of degree `n^2 - 1` with leading coefficient 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ P : ℚ[X], P.Monic ∧ P.natDegree = n ^ 2 - 1 ∧
    ∀ (F : Type) [Field F] [Fintype F], (numRegSS n F : ℚ) = P.eval (Fintype.card F : ℚ) := by
  sorry

end OMA.S_mo_328160
