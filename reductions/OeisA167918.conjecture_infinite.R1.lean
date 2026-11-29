import FormalConjectures.OEIS.«167918»

-- Reduction OeisA167918.conjecture_infinite.R1 of
-- Smallest index k > n such that (p_k+p_k+1)/(p_n+p_n+1) is an integer >= 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "`S n` divides some later `S k`"

In A167918, `P i` is the `i`-th prime (`P 1 = 2`) and `S i = P i + P (i+1)` is the sum of two
consecutive primes. The entry defines `a n` as the least `k > n` with `S n ∣ S k`, and its first
conjecture is that this never fails: for every `n > 0` there is `k > n` with `S n ∣ S k`.

I computed `S i` from the primes below `2000000` (148933 primes) and searched, for every
`n ≤ 2000`, the least `k > n` with `S n ∣ S k`. All `2000` indices have a witness; the deepest
search was for `n = 1939`, where `S 1939 = 33598` and the first multiple of it among the later sums is
`S 93581 = 2419056 = 72 * 33598`. Small indices are cheap (`n = 1`: `S 1 = 5` divides
`S 6 = 13 + 17 = 30`; `n = 2`: `S 2 = 8` divides `S 5 = 11 + 13 = 24`), and the witness index stays
below `93581` throughout the checked range.

What stays open is the tail. `S n` is `2 p_n` plus the prime gap, so the divisibility `S n ∣ S k` asks
for a later pair of consecutive primes whose sum is an exact multiple of a fixed even number; nothing
known guarantees such a pair, and the entry's own follow-up questions (the size of `a n` and whether
`S (a n) / S n` is bounded) show that even the shape of the witnesses is uncontrolled.

* `H1` (checked range): for every `n` with `0 < n ≤ 2000` there is `k > n` with `S n ∣ S k`. Finite:
  the primes below `2 * 10^6`, the sums `S i`, and an explicit witness search (`n = 1939` needs
  `k = 93581`).
* `H2` (the open tail): the same for every `n > 2000`. This is the whole difficulty: a prescribed even
  divisor must reappear among the sums of two consecutive primes.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R1

/-- The checked range: for every `n` with `0 < n ≤ 2000` there is `k > n` with `S n ∣ S k` (primes
below `2 * 10^6`; the deepest witness is `n = 1939`, `k = 93581`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 2000 → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

/-- The open tail: the same for every `n > 2000`. Nothing is known here: a fixed even number has to
reappear as the sum of two consecutive primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture_infinite := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA167918_conjecture_infinite_R1
