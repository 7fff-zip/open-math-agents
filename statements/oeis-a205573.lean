import Mathlib

/-!
# A205573: Array M read by antidiagonals in which successive rows evidently converge to A001405

Source: https://oeis.org/A205573

Name (from the entry): Array M read by antidiagonals in which successive rows evidently
converge to A001405 (central binomial coefficients).

Definition (from the formula section of the entry): Let N = 2*n+3. For each n > 0, define the
(n+1) X (n+1) tridiagonal unit-primitive matrix B_n = A_{N,1} = [0,1,0,...,0; 1,0,1,0,...,0;
0,1,0,1,0,...,0; ...; 0,...,0,1,0,1; 0,...,0,1,1], and put B_0 = [1]. Then, for all n,
M(n,k) = [(B_n)^k]_{n+1,n+1}, k = 0,1,..., where X_{n+1,n+1} denotes the lower right corner
entry of X.

Conjecture (from the comment section of the entry, L. Edson Jeffery, Jan 29 2012):
CONJECTURE 1. Let M(n,k) (n,k >= 0) denote the entry in row n and column k of the array. For
all n, M(n,j) = A001405(j), j = 0,...,2*n+1; hence row n of M -> A001405 as n -> infinity.

Formalization notes.
* Rows and columns are indexed from 0 (n, k >= 0), as in the conjecture.
* `B n` is the (n+1) X (n+1) matrix over the natural numbers indexed by Fin (n+1) (index 0 is
  the first row, index n the last row): its entry (i,j) is 1 when |i - j| = 1 or i = j = n,
  and 0 otherwise. This is exactly the displayed tridiagonal matrix (ones on the sub- and
  super-diagonal, a single 1 in the lower right corner). For n = 0 the same rule gives the
  1 X 1 matrix [1], which is B_0.
* `M n k` is the lower right corner entry (index Fin.last n) of the k-th matrix power of B n.
* A001405(j) = binomial(j, floor(j/2)), written `Nat.choose j (j / 2)`.
* The first conjunct is the displayed claim: M(n,j) = A001405(j) for all n >= 0 and all
  0 <= j <= 2*n+1. The second conjunct renders the convergence of the rows to A001405 (the
  entries are natural numbers, so pointwise convergence means: for each column j, the entry
  M(n,j) equals A001405(j) for all sufficiently large n).
* The entry also records two further, separately numbered conjectures (CONJECTURE 2 on the
  row generating functions via A115139 and A108299, CONJECTURE 3 on the column generating
  functions via A191314); they are not part of this statement.
-/

namespace OMA.S_oeis_a205573

/-- B_n: the (n+1) X (n+1) tridiagonal 0-1 matrix with ones next to the diagonal and a one in
the lower right corner. -/
def B (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = n ∧ j.val = n) then 1 else 0

/-- M(n,k): the lower right corner entry of (B_n)^k. -/
def M (n k : ℕ) : ℕ := (B n ^ k) (Fin.last n) (Fin.last n)

theorem main :
    (∀ n j : ℕ, j ≤ 2 * n + 1 → M n j = Nat.choose j (j / 2)) ∧
    (∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M n j = Nat.choose j (j / 2)) := by
  sorry

end OMA.S_oeis_a205573
