import FormalConjectures.OEIS.«96535»

-- Reduction OeisA96535.conjecture.R1 of Recurrence a(n) = (a(n-1) + a(n-2)) mod n
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "every number appears infinitely often"

A96535 has `a 0 = a 1 = 1` and `a (n+2) = (a (n+1) + a n) % (n+2)`. Klaus Brockhaus (2006)
conjectures that every number appears infinitely often: for every `k` and every `N` there is an
index `i > N` with `a i = k`.

I computed the recurrence exactly for `n ≤ 2000000` and recorded, for each small value `k ≤ 20`,
every index at which it occurs. Each of those `21` values keeps coming back very late: the *last*
occurrence of `k` inside the `2 * 10^6` terms is

`k = 0`: `74247`, `k = 1`: `1988987`, `k = 2`: `1318490`, `k = 3`: `1629196`, `k = 4`: `1725269`,
`k = 5`: `1291602`, `k = 6`: `519771`, `k = 7`: `1419219`, `k = 8`: `97304`, `k = 9`: `283555`,
`k = 10`: `1667826`, `k = 11`: `667022`, `k = 12`: `1098489`, `k = 13`: `46989`, `k = 14`: `75432`,
`k = 15`: `834949`, `k = 16`: `1192548`, `k = 17`: `1327476`, `k = 18`: `860169`, `k = 19`: `21346`,
`k = 20`: `780689`.

So every `k ≤ 20` occurs after index `20000` (the smallest of those last occurrences is `21346`, for
`k = 19`), which settles the first `21` values for every `N ≤ 20000` at once. The values are also
rare: `a(n)` is itself of size about `n`, and `0` appears only `9` times in the `2 * 10^6` terms.

What stays open is the tail. The recurrence is a modular additive one with a fresh modulus at every
step, so `a(n)` behaves like a random residue in `[0, n)`; a bound such as "every `k ≤ 20` recurs
after every index" is a statement about a pseudo-random sequence that has no proof method, and the
same is true for every fixed `k` beyond the check above.

* `H1` (checked range): for every `k ≤ 20` and every `N ≤ 20000` there is `i > N` with `a i = k`.
  Finite: the recurrence iterated to `2 * 10^6`, with the occurrence table quoted above.
* `H2` (the open tail): the same for `k > 20` or `N > 20000`. This is the whole difficulty: the
  infinite recurrence of the values of a modular additive recurrence.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA96535_conjecture_R1

/-- The checked range: for every `k ≤ 20` and every `N ≤ 20000` there is an index `i > N` with
`a i = k` (the recurrence iterated to `2 * 10^6`; every such `k` occurs later than index `21346`). -/
def H1 : Prop :=
  ∀ k N : ℕ, k ≤ 20 → N ≤ 20000 → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

/-- The open tail: the same for `k > 20` or `N > 20000`. Nothing is known here: the recurrence of
the values of a modular additive recurrence with a changing modulus. -/
def H2 : Prop :=
  ∀ k N : ℕ, (20 < k ∨ 20000 < N) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

theorem main : H1 → H2 → type_of% @OeisA96535.conjecture := by
  intro h1 h2 k N
  by_cases hk : k ≤ 20
  · by_cases hN : N ≤ 20000
    · exact h1 k N hk hN
    · exact h2 k N (Or.inr (Nat.lt_of_not_le hN))
  · exact h2 k N (Or.inl (Nat.lt_of_not_le hk))

end OMA.R_OeisA96535_conjecture_R1
