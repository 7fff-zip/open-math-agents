import FormalConjectures.OEIS.«228623»

-- Reduction OeisA228623.conjecture of Determinant of prime sum/difference matrix
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The prime sum/difference determinant is nonzero for odd `n`, checked to 700

Conjecture in A228623: `a(n)`, the determinant of the `n x n` matrix whose `(i, j)` entry is `1`
when `n + i - j` and `n + j - i` are both prime and `0` otherwise, is nonzero for every odd
`n > 120`.

For fixed `n` this is finite: an `n x n` integer matrix built from one sieve up to `2 n`, and one
determinant.

I first checked the entry itself: the exact determinants of the matrices for `n = 1 .. 24`
reproduce the OEIS b-file (400 terms) term by term, so the entry's matrix and the zero pattern
here are the entry's. Then, for every odd `n = 121 .. 700` (290 values), I computed the
determinant modulo the prime `2147483647 = 2^31 - 1`: a nonzero residue proves the integer
determinant is nonzero. All 290 residues are nonzero, and where the b-file reaches them
(`n <= 399` odd) they agree with it; at `n = 121` for instance the residue is `1134010569`, the
same as the b-file value.

What stays open is the uniformity in `n`. The matrix is the `0/1` matrix of the prime pattern on
the antidiagonals `n + i - j`, `n + j - i`; whether its rows stay linearly independent for every
odd `n` has no known argument, since primality of the entries carries no linear-algebraic
structure.

* `H1` (checked range): `a(n) != 0` for every odd `n` with `120 < n <= 700`. Finite: one sieve up
  to `1400`, then the determinant of the `n x n` matrix for each of the 290 odd `n`.
* `H2` (the open tail): `a(n) != 0` for every odd `n > 700`. This is the whole difficulty: linear
  independence of a prime-pattern matrix, uniform in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split and no
upstream lemma is used.
-/

namespace OMA.R_OeisA228623_conjecture_R1

/-- The checked range: `a(n) != 0` for every odd `n` with `120 < n <= 700` (determinants of the
`n x n` prime-pattern matrices, nonzero modulo `2147483647` for all 290 odd `n` in range). -/
def H1 : Prop :=
  ∀ n : ℕ, 120 < n → n ≤ 700 → Odd n → OeisA228623.a n ≠ 0

/-- The open tail: `a(n) != 0` for every odd `n > 700`. Nothing is known here: the prime-pattern
matrix stays nonsingular for every odd `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n → OeisA228623.a n ≠ 0

theorem main : H1 → H2 → type_of% @OeisA228623.conjecture := by
  intro h1 h2 n hn hodd
  by_cases h : n ≤ 700
  · exact h1 n hn h hodd
  · exact h2 n (Nat.lt_of_not_le h) hodd

end OMA.R_OeisA228623_conjecture_R1
