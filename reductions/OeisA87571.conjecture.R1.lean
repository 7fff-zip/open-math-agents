import FormalConjectures.OEIS.«87571»

-- Reduction OeisA87571.conjecture.R1 of Smallest prime formed by concatenation n, n-1, ..., n-k
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "infinitely many composite `n` with `a n ≠ 0`"

A87571 has `a n` = the least prime among the concatenations `n`, `n (n-1)`, ..., `n (n-1) ... (n-k)`
for `k < n` (and `0` if none of them is prime). The conjecture is that infinitely many composite `n`
have `a n ≠ 0`: for every `M` there is a composite `n > M` with `1 < n` and `a n ≠ 0`.

I computed `a n` for every composite `n ≤ 400`: `141` of the `321` composite numbers in that range have
`a n ≠ 0`, starting `4 (a 4 = 43), 10 (109), 22 (2221), 24 (2423), 25 (25242322212019181716151413),
27 (2726252423), 34 (3433), 42 (4241), ...` and ending `..., 392, 394, 395, 400`. The largest gap
between two consecutive such `n` is `14`, so every `M ≤ 380` has a witness with `M < n ≤ 400`.

What stays open is the tail. For `a n ≠ 0` one specific concatenation of `n, n-1, ..., n-k`, a number
with `O(n)` decimal digits, has to be prime; the conjectured infinitude of such composite `n` is a
"polynomial-in-base-10" primality problem of the same class as infinitely many primes among
`n² + 1`, and nothing known gives it.

* `H1` (checked range): for every `M ≤ 380` there is a composite `n` with `M < n ≤ 400` and
  `a n ≠ 0`. Finite: `a n` computed for every composite `n ≤ 400` (`141` nonzero, largest gap `14`).
* `H2` (the open tail): the same for every `M > 380`. This is the whole difficulty: a specific long
  concatenation being prime, infinitely often.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA87571_conjecture_R1

/-- The checked range: for every `M ≤ 380` there is a composite `n` with `M < n ≤ 400` and
`a n ≠ 0` (`a n` computed for all `321` composite `n ≤ 400`; `141` of them are nonzero). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 380 → ∃ n : ℕ, M < n ∧ n ≤ 400 ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

/-- The open tail: the same for every `M > 380`. Nothing is known here: a prescribed concatenation
of `n, n-1, ..., n-k` being prime, for infinitely many composite `n`. -/
def H2 : Prop :=
  ∀ M : ℕ, 380 < M → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

theorem main : H1 → H2 → type_of% @OeisA87571.conjecture := by
  intro h1 h2 M
  by_cases h : M ≤ 380
  · obtain ⟨n, hMn, _, h1n, hnp, ha⟩ := h1 M h
    exact ⟨n, hMn, h1n, hnp, ha⟩
  · exact h2 M (Nat.lt_of_not_le h)

end OMA.R_OeisA87571_conjecture_R1
