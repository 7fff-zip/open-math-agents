import Mathlib

/-!
# Are the ranks of the following matrices given by these simple expressions?

Source: https://mathoverflow.net/questions/478520/are-the-ranks-of-the-following-matrices-given-by-these-simple-expressions
Credit: @xor2k

The question (MathOverflow 478520) reads:
  Let $N$ be a positive integer and $S(N)$ be the symmetric group on $N$ letters. Below we
  consider two rectangular matrices $A_N$ and $B_N$ of size $N^2\times N!$ whose rows are
  indexed by pairs of integers from $1$ to $N$ and columns are indexed by the permutations
  from $S(N)$. [...]
  $$(A_N)_{(i,j),w}=\begin{cases} 1,\ \text{if}\ w(i)=j,\\ 0,\ \text{otherwise}.\end{cases}$$
  [...]
  Conjecture 1: One has $\operatorname{rk}(A_N)=(N-1)^2+1$
  [...]
  $$(B_N)_{(i,j),w}=\begin{cases} 1,\ \text{if}\ w(i)=j,\ \text{and}\ w(j)\neq i,\\
  -1,\ \text{if}\ w(j)=i,\ \text{and}\ w(i)\neq j,\\ 0,\ \text{otherwise}.\end{cases}$$
  Conjecture 2: One has $\operatorname{rk}(B_N)=\cfrac{(N-2)(N-1)}{2}$
The title asks whether the ranks are given by these expressions; `main` states both
conjectures for every positive integer `N`.

Where it is settled: the cached page has no answer post.

Conventions:
* The letters `1, ..., N` are `Fin N` (that is `0, ..., N-1`); permutations are
  `Equiv.Perm (Fin N)`; the row `(i, j)` is the pair `(i, j) : Fin N × Fin N`.
* The matrices are integer matrices; the rank is taken over the rationals `ℚ` (`Matrix.rank`),
  which is the same as the rank over the reals or the complex numbers.
* `(N - 2) * (N - 1) / 2` is natural number arithmetic; for `N ≥ 2` the product is even and the
  division is exact, and for `N = 1` the truncated value `0 * 0 / 2 = 0` equals the value
  `(-1) * 0 / 2 = 0` of the formula.
-/

namespace OMA.S_mo_478520

/-- The matrix `A_N`: the entry at row `(i, j)` and column `w` is `1` if `w i = j`, else `0`. -/
def A (N : ℕ) : Matrix (Fin N × Fin N) (Equiv.Perm (Fin N)) ℚ :=
  fun p w => if w p.1 = p.2 then 1 else 0

/-- The matrix `B_N`: the entry at row `(i, j)` and column `w` is `1` if `w i = j` and
`w j ≠ i`, `-1` if `w j = i` and `w i ≠ j`, and `0` otherwise. -/
def B (N : ℕ) : Matrix (Fin N × Fin N) (Equiv.Perm (Fin N)) ℚ :=
  fun p w =>
    if w p.1 = p.2 ∧ w p.2 ≠ p.1 then 1
    else if w p.2 = p.1 ∧ w p.1 ≠ p.2 then -1
    else 0

/-- Conjectures 1 and 2: for every positive integer `N`, `rk A_N = (N-1)^2 + 1` and
`rk B_N = (N-2)(N-1)/2`. -/
theorem main :
    ∀ N : ℕ, 1 ≤ N →
      (A N).rank = (N - 1) ^ 2 + 1 ∧ (B N).rank = (N - 2) * (N - 1) / 2 := by
  sorry

end OMA.S_mo_478520
