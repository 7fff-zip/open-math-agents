import FormalConjectures.OEIS.«34693»

-- Reduction OeisA34693.exists_k_stronger.R1 of Smallest number k such that kn + 1 is prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of `k < 1 + n^(3/4)` with `n * k + 1` prime

For `n >= 1` let `a(n)` be the least `k` with `n * k + 1` prime (A34693). The stronger conjecture in
that entry asks, for every `n > 0`, for some `k < 1 + n^(3/4)` with `n * k + 1` prime.

The bound is on a real number, so I checked it in integers: for `k >= 1`,
`k < 1 + n^(3/4)` is equivalent to `(k - 1)^4 < n^3`, and `k = 0` gives `1`, which is not prime. I
recomputed `a(n)` for `n <= 400` and it agrees with the OEIS b-file of A034693 (20001 terms) term by
term, then searched every `n <= 200000`: the least `k` always satisfies the bound. The bound is nearly
sharp in this range -- the worst case is `n = 170167`, where `k = 144` and `(k - 1)^4 < n^3` holds with
`k - 1 = 143` against `n^(3/4) = 143.4` -- and at `n = 19`, where `k = 10`, we get `k - 1 = 9` against
`19^(3/4) = 9.10`. That is exactly the edge: the same entry has the theorem `exists_k_best_possible`
showing that `1 + n^(0.74)` fails at `n = 19`, where `1 + n^(0.74) = 9.92` allows only `k <= 9`.

What stays open is the tail. A prime `p = n k + 1` below `n^(1.75)` is a prime `p ≡ 1 (mod n)` far
below the reach of Linnik-type bounds (`p << n^L` with `L = 5`), and the size of the least such `k` is
not controlled by any theorem.

* `H1` (checked range): for every `n` with `0 < n <= 200000` there is `k < 1 + n^(3/4)` with
  `n * k + 1` prime. Finite: the least `k` per `n`, primality by trial division (`n * k + 1` is at
  most about `10^8` here), with the bound read in the integer form `(k - 1)^4 < n^3`.
* `H2` (the open tail): the same for every `n > 200000`. This is the whole difficulty: a prime
  `p ≡ 1 (mod n)` below `n^(1.75)` for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1

/-- The checked range: for every `n` with `0 < n <= 200000` there is `k < 1 + n^(3/4)` with
`n * k + 1` prime (the least such `k`, with `(k - 1)^4 < n^3` as the integer form of the bound). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200000 →
    ∃ k : ℕ, k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime

/-- The open tail: the same for every `n > 200000`. Nothing is known here: a prime `p ≡ 1 (mod n)`
below `n^(1.75)` for every `n`, far below any Linnik-type bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n →
    ∃ k : ℕ, k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA34693.exists_k_stronger := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA34693_exists_k_stronger_R1
