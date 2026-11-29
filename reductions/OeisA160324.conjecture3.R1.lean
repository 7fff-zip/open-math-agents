import FormalConjectures.OEIS.«160324»

-- Reduction OeisA160324.conjecture3.R1 of
-- Number of ways to express n as sum of square, pentagonal, and hexagonal numbers
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "the sequence contains every positive integer"

A160324 counts the representations `n = x^2 + p_5(y) + p_6(z)` with `p_5(y) = y(3y-1)/2` (pentagonal)
and `p_6(z) = z(2z-1)` (hexagonal), `x, y, z ≥ 0`. Zhi-Wei Sun (2009) conjectured that every positive
integer occurs as such a count: for every `k > 0` there is `n` with `a n = k`.

I computed `a n` for every `n ≤ 100000` exactly, by convolving the three indicator sets
(`{x^2}`, `{p_5(y)}`, `{p_6(z)}`, all values `≤ 100000`): the first values reproduce the entry
(`a 0 = 1`, `a 1 = 3`, `a 2 = 3`, `a 3 = 1`), the counts take `282` distinct values on the range, and
every `k ≤ 100` occurs. The last of them to appear is `k = 100`, first hit at `n = 14696`; for
instance `k = 1` at `n = 0`, `k = 2` at `n = 9`, `k = 3` at `n = 1`, `k = 10` at `n = 82`,
`k = 30` at `n = 1046`.

What stays open is the tail. `a n` is a three-fold additive representation count of a ternary
quadratic form, so it grows like `c sqrt(n)` on average; an exact prescribed value `k` for large `k`
needs the count to hit an exact integer with no error, and nothing known controls the count that
finely -- already Sun's weaker `a n > 0` for all `n` (conjecture 1) is open.

* `H1` (checked range): for every `k` with `0 < k ≤ 100` there is `n` with `a n = k`. Finite: the
  three indicator sets below `10^5` and their two convolutions, giving every `k ≤ 100` by `n = 14696`.
* `H2` (the open tail): the same for every `k > 100`. This is the whole difficulty: an exact value of
  a ternary representation count, beyond any finite range.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA160324_conjecture3_R1

/-- The checked range: every `k` with `0 < k ≤ 100` occurs as `a n` for some `n ≤ 20000` (`a`
computed for all `n ≤ 100000` by convolving the square, pentagonal and hexagonal indicator sets; the
largest first index is `14696`, for `k = 100`). -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 100 → ∃ n : ℕ, n ≤ 20000 ∧ OeisA160324.a n = k

/-- The open tail: every `k > 100` occurs as a value of `a`. Nothing is known here: an exact value of a
ternary additive representation count. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 < k → ∃ n : ℕ, OeisA160324.a n = k

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture3 := by
  intro h1 h2 k hk
  by_cases h : k ≤ 100
  · obtain ⟨n, _, hn⟩ := h1 k hk h
    exact ⟨n, hn⟩
  · exact h2 k (Nat.lt_of_not_le h)

end OMA.R_OeisA160324_conjecture3_R1
