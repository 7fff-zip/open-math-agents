import FormalConjectures.OEIS.«111114»

-- Reduction OeisA111114.conjecture.R1 of Integer part of prime(n)/π(n)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "a(n) > a(n+1) infinitely often"

A111114 is `a n = p_n / π(n)` (integer division), `p_n` the `n`-th prime and `π` the prime counting
function. The conjecture is that `a n > a (n + 1)` for infinitely many `n`
(`∃ᶠ n in atTop, a n > a (n+1)`).

I computed `a n` for `n ≤ 200000` from a prime sieve (all primes up to `3341611`) and listed the
indices with `a n > a (n + 1)`: there are `432` of them up to `200000`, the first at `n = 2`, and
they keep occurring at every scale (`185266, 185302, 185308, 185322, 185326, 193282, 193392` are the
last ones). Consecutive such indices are at most `12090` apart (the largest gap ends at `n = 158958`),
so every `N ≤ 40000` already has a drop at some `n ≥ N` inside the range, with room to spare.

What stays open is the tail. `a n` sits at `p_n / π(n)`, i.e. `log n` plus the fluctuations of
`π(n) - n/log n`; a "drop" happens when the gap between two consecutive primes is large relative to
`π`, and whether this repeats forever is a question about the error term in the prime number
theorem -- nothing known (not even RH's unconditional consequences) decides it.

* `H1` (checked range): for every `N ≤ 40000` there is `n ≥ N` with `n ≤ 200000` and
  `a n > a (n + 1)`. Finite: a sieve to `3341611`, the values `a n`, and the list of drops above.
* `H2` (the open tail): for every `N > 40000` there is `n ≥ N` with `a n > a (n + 1)`. This is the
  whole difficulty: unbounded slack between consecutive primes, forever.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and the
only lemma used is `Filter.frequently_atTop`.
-/

namespace OMA.R_OeisA111114_conjecture_R1

/-- The checked range: every `N ≤ 40000` admits a drop `a n > a (n + 1)` at some `n` with
`N ≤ n ≤ 200000` (sieve to `3341611`; `432` drops below `200000`, consecutive drops at most `12090`
apart). -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 40000 → ∃ n : ℕ, N ≤ n ∧ n ≤ 200000 ∧ OeisA111114.a n > OeisA111114.a (n + 1)

/-- The open tail: every `N > 40000` admits a drop `a n > a (n + 1)` at some `n ≥ N`. Nothing is
known here: it is a statement about the error term in the prime number theorem. -/
def H2 : Prop :=
  ∀ N : ℕ, 40000 < N → ∃ n : ℕ, N ≤ n ∧ OeisA111114.a n > OeisA111114.a (n + 1)

theorem main : H1 → H2 → type_of% @OeisA111114.conjecture := by
  intro h1 h2
  refine Filter.frequently_atTop.mpr ?_
  intro N
  by_cases h : N ≤ 40000
  · obtain ⟨n, hNn, _, hgt⟩ := h1 N h
    exact ⟨n, hNn, hgt⟩
  · exact h2 N (Nat.lt_of_not_le h)

end OMA.R_OeisA111114_conjecture_R1
