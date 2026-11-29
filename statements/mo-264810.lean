import Mathlib

/-!
# Determinant of dyadically recursive matrices (Part II)

Source: https://mathoverflow.net/questions/264810
Credit: @koolkao

## The problem (as the source states it)

Define the $2^{n-1}\times 2^{n-1}$ matrix $A_n$ recursively as follows:
$A_1(a_1)=\begin{pmatrix} a_1\end{pmatrix}$ and
$$A_n(a_1,\dots,a_n)=\begin{pmatrix} A_{n-1}(a_1,\dots,a_{n-1})& a_nJ_{n-1}\\
-a_nJ_{n-1}&A_{n-1}(a_1,\dots,a_{n-1}) \end{pmatrix}.$$
Here $J_n$ is a $2^{n-1}\times 2^{n-1}$ matrix with $1$'s on the antidiagonal and zeros elsewhere.

Example. For $n=2$ and $n=3$, we have
$$A_2(a_1,a_2)=\begin{pmatrix} a_1&a_2\\-a_2&a_1\end{pmatrix}
\qquad\text{and} \qquad
A_3(a_1,a_2,a_3)=\begin{pmatrix} a_1&a_2&0&a_3\\-a_2&a_1&a_3&0\\0&-a_3&a_1&a_2\\-a_3&0&-a_2&a_1
\end{pmatrix}.$$

Question. Is there a closed (or interesting) formula for the determinant $\det(A_n)$?

## Formalization notes

* The source does not name a ring; the entries are treated as elements of an arbitrary commutative
  ring `R` (this contains the real, complex and integer cases, and the polynomial identity itself).
* The sequence `a₁, a₂, …` is a function `a : ℕ → R`, used at the indices `1, …, n` only
  (`a 0` is never read). `A a n` is `A_n(a_1, …, a_n)`.
* `A a n` and `J R n` are matrices indexed by `Fin (2^(n-1))`, as in the source. The block form
  is `Matrix.fromBlocks`, reindexed from `Fin (2^(n-2)) ⊕ Fin (2^(n-2))` to `Fin (2^(n-1))` by
  `finSumFinEquiv` (left summand = first `2^(n-2)` rows/columns, right summand = last ones),
  followed by the cast `2^(n-2) + 2^(n-2) = 2^(n-1)`. The value of `A a 0` is irrelevant junk (`0`).
* `1`s on the antidiagonal: entry `(i, j)` (0-based) of `J R n` is `1` iff `i + j + 1 = 2^(n-1)`.
* Answer stated: for every `n ≥ 2`, `det A_n = (a_1² + ⋯ + a_n²)^(2^(n-2))`. (In the thread
  Robert Israel's comment reads `(a_1² + ⋯ + a_n²)^(2^(n-1))`; that exponent is off by one: `A_n`
  has size `2^(n-1)` with entries of degree 1, so `det A_n` has degree `2^(n-1)`, and `A_2`, `A_3`
  above give `s` and `s²`. Darij Grinberg's comment `det(A_n)² = s^(2^(n-1))` agrees with the
  exponent here.) For `n = 1`, `det A_1 = a_1`, which is not of this form, so `n ≥ 2` is assumed.
-/

namespace OMA.S_mo_264810

/-- `J_n`: the `2^(n-1) × 2^(n-1)` matrix with `1`'s on the antidiagonal and zeros elsewhere. -/
def J (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) R :=
  Matrix.of fun i j => if (i : ℕ) + j + 1 = 2 ^ (n - 1) then 1 else 0

/-- The index identification `Fin (2^(n-2)) ⊕ Fin (2^(n-2)) ≃ Fin (2^(n-1))` (here for `n + 2`). -/
def blockEquiv (n : ℕ) : Fin (2 ^ (n + 1 - 1)) ⊕ Fin (2 ^ (n + 1 - 1)) ≃ Fin (2 ^ (n + 2 - 1)) :=
  finSumFinEquiv.trans (finCongr (by
    rw [show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega, pow_succ]; ring))

/-- `A a n = A_n(a_1, …, a_n)`, defined by the source's recursion. -/
def A {R : Type*} [CommRing R] (a : ℕ → R) : (n : ℕ) → Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) R
  | 0 => 0
  | 1 => Matrix.of fun _ _ => a 1
  | n + 2 => Matrix.reindex (blockEquiv n) (blockEquiv n)
      (Matrix.fromBlocks (A a (n + 1)) (a (n + 2) • J R (n + 1))
        (-(a (n + 2) • J R (n + 1))) (A a (n + 1)))

/-- For `n ≥ 2`, `det A_n = (a_1² + ⋯ + a_n²)^(2^(n-2))`. -/
theorem main : ∀ (R : Type) [CommRing R] (a : ℕ → R) (n : ℕ), 2 ≤ n →
    (A a n).det = (∑ i ∈ Finset.Icc 1 n, a i ^ 2) ^ (2 ^ (n - 2)) := by
  sorry

end OMA.S_mo_264810
