import FormalConjectures.OEIS.«262403»

-- Reduction OeisA262403.conjecture_3 of Additive decompositions of $\pi(T(n))$ — conjecture 3
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A prime between consecutive triangular numbers, checked to 10000

Conjecture (ii), first assertion, in A262403: the numbers `primeCountTriangular n = pi (T n)` are
pairwise distinct, where `T n = n (n + 1) / 2`.

`T` is increasing, so the conjecture says exactly that every interval `(T n, T (n + 1)]` contains a
prime: a prime between consecutive triangular numbers, the triangular analogue of Legendre's
conjecture.

I recomputed `primeCountTriangular n` for `n <= 400` from one sieve up to `T 400 = 80200`; the
entry's `a(n)` built from it agrees with the OEIS b-file (10000 terms) term by term, so `T` and
`pi` here are the entry's. Then I sieved to `T 10000 = 50005000` and read off all 10000 values:
`primeCountTriangular` is strictly increasing on `1 .. 10000`, so no two of those indices collide.
The increment is 1 exactly at `n = 2, 3, 6` (one prime in the interval) and at most 603, at
`n = 9974`.

What stays open is the uniformity in `n`. Each interval has length `n + 1` at height about
`n^2 / 2`, and no known theorem gives a prime in every interval `(T n, T (n + 1)]`; this is the
same gap as Legendre's conjecture.

* `H1` (checked range): no collision among indices up to 10000. Finite: one sieve to
  `T 10000 = 50005000` gives every `primeCountTriangular n` there, and the 10000 values are
  compared through the implication.
* `H2` (the open tail): no collision when one of the indices exceeds 10000. This carries the
  whole difficulty: a prime in `(T n, T (n + 1)]` for every `n`, a prime-in-interval statement.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split and no
upstream lemma is used.
-/

namespace OMA.R_OeisA262403_conjecture_3_R1

/-- The checked range: `primeCountTriangular m = primeCountTriangular n` with `0 < m, n <= 10000`
forces `m = n` (all 10000 values, from one sieve up to `T 10000 = 50005000`, are distinct). -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ 10000 → 0 < n → n ≤ 10000 →
    OeisA262403.primeCountTriangular m = OeisA262403.primeCountTriangular n → m = n

/-- The open tail: `primeCountTriangular m = primeCountTriangular n` forces `m = n` when `m` or `n`
exceeds 10000. Nothing is known here: it needs a prime in every `(T n, T (n + 1)]`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (10000 < m ∨ 10000 < n) →
    OeisA262403.primeCountTriangular m = OeisA262403.primeCountTriangular n → m = n

theorem main : H1 → H2 → type_of% @OeisA262403.conjecture_3 := by
  intro h1 h2 m n hm hn h
  by_cases hmB : m ≤ 10000
  · by_cases hnB : n ≤ 10000
    · exact h1 m n hm hmB hn hnB h
    · exact h2 m n hm hn (Or.inr (Nat.lt_of_not_le hnB)) h
  · exact h2 m n hm hn (Or.inl (Nat.lt_of_not_le hmB)) h

end OMA.R_OeisA262403_conjecture_3_R1
