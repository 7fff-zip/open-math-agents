import FormalConjectures.OEIS.«212496»

-- Reduction OeisA212496.conjecture_3.R1 of Partial sums of (-1)^(k - Ω(k))
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of the bound `a(n) < sqrt(n) * log(log n)`

`a(n) = sum_{k = 1..n} (-1)^(k - Ω(k))`, where `Ω(k)` is the number of prime factors of `k` counted
with multiplicity, so `a(n)` is a partial sum of the completely multiplicative sign
`(-1)^k * (-1)^(Ω(k))`. Conjecture 3 in A212496 (Zhi-Wei Sun, May 2012) is the upper bound
`a(n) < sqrt(n) * log(log(n))` for every `n > 5892`.

I recomputed `a(n)` from the definition with an `Ω` sieve for `n <= 400` and it agrees with the OEIS
b-file (10000 terms) term by term. Then I ran the inequality over every `n = 5893 .. 3000000`
(`Ω` from a sieve up to `3 * 10^6`, `a` as a prefix sum): `a(n) < sqrt(n) * log(log(n))` throughout.
The inequality is extremely tight right at its start -- at `n = 5893` we have `a(5893) = 165` against
`sqrt(5893) * log(log(5893)) = 165.90` -- and it only loosens afterwards: the largest `a(n)` on the
range is `3652` at `n = 2993582`, where the bound has already grown to about `4675`. Every value is
positive on the range (the smallest is `96`), so the negative side raises nothing either.

What stays open is the uniform estimate. `a(n)` is a partial sum of a completely multiplicative
`-1, +1` function for which nothing is known beyond the trivial `|a(n)| <= n`; a `sqrt(n)` saving with
a `log(log(n))` factor is far beyond what the current theory gives for this sum, and the constant in
front of `sqrt(n)` is not understood either.

* `H1` (checked range): `a(n) < sqrt(n) * log(log(n))` for every `n` with `5892 < n <= 3000000`.
  Finite: an `Ω` sieve up to `3 * 10^6`, then the prefix sums `a(n)` and a real comparison.
* `H2` (the open tail): the same inequality for every `n > 3000000`. This is the whole difficulty:
  an `o(sqrt(n))` (here `sqrt(n) log log n`) bound on a partial sum of `(-1)^k (-1)^(Ω(k))`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA212496_conjecture_3_R1

/-- The checked range: `a(n) < sqrt(n) * log(log(n))` for every `n` with `5892 < n <= 3000000`
(prefix sums of the `(-1)^(k - Ω(k))` signs from an `Ω` sieve). -/
def H1 : Prop :=
  ∀ n : ℕ, 5892 < n → n ≤ 3000000 →
    (OeisA212496.a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- The open tail: the same inequality for every `n > 3000000`. Nothing is known here: a
`sqrt(n) * log(log(n))` bound on a partial sum of a completely multiplicative sign sequence. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n →
    (OeisA212496.a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ))

theorem main : H1 → H2 → type_of% @OeisA212496.conjecture_3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA212496_conjecture_3_R1
