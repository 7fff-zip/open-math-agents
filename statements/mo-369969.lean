import Mathlib

/-!
# Twin primes between consecutive triangular numbers

Source: https://mathoverflow.net/questions/369969
Credit: @jarrettbranch

Comparing twin primes with the triangular numbers `B = 1, 3, 6, 10, 15, …`, the asker observes
(checked up to `18413346`): *If B < 188806: There are 35 consecutive numbers that have no twin primes
between them. If B > 188805: So far all of the consecutive numbers have twin primes between them*,
and asks whether this is a known conjecture.

Conventions:
* `T n = n(n+1)/2`. A twin prime pair lies between `T n` and `T (n+1)` when `T n < p` and
  `p + 2 < T (n+1)` with `p, p + 2` prime. (A search to `2·10^7` finds the last gap starting at
  `T 613 = 188191`; `T 614 = 188805`.)
* `main` states the observed pattern: for every `n` with `T n ≥ 188805` there is a twin prime pair
  between `T n` and `T (n+1)`.
-/

namespace OMA.S_mo_369969

/-- The `n`-th triangular number. -/
def T (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The conjecture suggested in mo-369969. -/
theorem main : ∀ n : ℕ, 188805 ≤ T n →
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  sorry

end OMA.S_mo_369969
