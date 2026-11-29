import Mathlib

/-!
# Cofactor matrices and positive semi-definiteness

Source: https://mathoverflow.net/questions/414812
Credit: @xor2k

The text below was taken from the catalogue copy of the question (the cached page was not
available); the answers on the page were not available, so no disclosure about them can be
made.

The question (Denis Serre, MathOverflow 414812, 27 January 2022) reads:
  If A is an n x n matrix with real entries, let me write hat A its cofactor matrix. Since the
  map A -> hat A is polynomial, homogeneous of degree n-1, it can be multi-linearized:
    hat A = P_{n-1}(A,...,A)
  where P_{n-1} : M_n(R)^{n-1} -> M_n(R) is multilinear and symmetric. For instance if n=3,
  then
    P_2(A,B) = (1/2) (hat(A+B) - hat A - hat B),   A,B in M_3(R).
  If A is symmetric, then so is hat A. Moreover, if A in Sym_n^+ (symmetric positive
  semi-definite), then so is hat A.
  Is it true that if A_1,...,A_{n-1} in Sym_n^+, then P_{n-1}(A_1,...,A_{n-1}) in Sym_n^+ ?
  I know that the answer is positive for n=3. [...]

What is stated: the positive answer to the question, for every n >= 2.

Reading choices:
* The cofactor matrix hat A has entry (i, j) equal to (-1)^(i+j) times the (i, j) minor of A;
  it is the transpose of the adjugate, written (Matrix.adjugate A)^T.
* P_{n-1} is given by the polarization formula
    P_{n-1}(A_1, ..., A_{n-1}) = (1/(n-1)!) * sum over all subsets S of {1, ..., n-1} of
                                 (-1)^(n-1-|S|) * hat(sum of A_i for i in S),
  which is the unique symmetric multilinear map whose diagonal is A -> hat A (the standard
  polarization of a homogeneous polynomial map of degree n-1). For n = 3 it is
  (1/2)(hat(A+B) - hat A - hat B + hat 0) with hat 0 = 0, the formula of the post.
* Sym_n^+ is Matrix.PosSemidef over the reals (symmetric and x^T M x >= 0 for all x); the
  conclusion asks that P_{n-1}(A_1, ..., A_{n-1}) is symmetric and positive semidefinite.
* n ranges over all n >= 2 (for n = 1 the map has no arguments).
* The A_i are indexed by Fin (n - 1).

Numeric check: 400 random tuples of integer positive semidefinite matrices (B^T B with random
small integer B of random rank), 100 each for n = 2, 3, 4, 5, computed in exact rational
arithmetic: the polarized cofactor matrix was symmetric with all principal minors >= 0 in every
case (and agreed with the n = 3 formula of the post).
-/

namespace OMA.S_mo_414812

/-- The cofactor matrix: entry `(i, j)` is `(-1)^(i+j)` times the `(i, j)` minor, i.e. the
transpose of the adjugate. -/
noncomputable def cofactorMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.adjugate A).transpose

/-- The symmetric multilinear map `P_{n-1}` with `P_{n-1}(A, ..., A) = cofactorMatrix A`, by
the polarization formula. -/
noncomputable def polarizedCofactor (n : ℕ) (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((n - 1).factorial : ℝ)⁻¹) •
    ∑ S : Finset (Fin (n - 1)), ((-1 : ℝ) ^ (n - 1 - S.card)) • cofactorMatrix (∑ i ∈ S, A i)

/-- If `A_1, ..., A_{n-1}` are positive semidefinite, so is `P_{n-1}(A_1, ..., A_{n-1})`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ,
    (∀ i, (A i).PosSemidef) → (polarizedCofactor n A).PosSemidef := by
  sorry

end OMA.S_mo_414812
