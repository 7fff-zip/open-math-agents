import Mathlib

/-!
# Primes q > p with (p + q)/2 prime

Source: https://mathoverflow.net/questions/378298
Credit: @jarrettbranch

The question: *If Goldbach's conjecture is true, given a prime p_n is surely possible to find another
prime q such that (p_n + q)/2 is also prime. But I ask: how far ahead do we have to look after p_n
to be sure to find it?* The asker tabulates the maximal index gaps `V(n)` and compares them with a
heuristic bound `U(n)`.

Conventions:
* The bound itself is left open in the question; `main` states the underlying existence claim that
  the question presupposes: every odd prime `p` has a larger prime `q` with `(p + q)/2` prime
  (`p + q` is even, so the division is exact).
-/

namespace OMA.S_mo_378298

/-- Every odd prime `p` has a prime `q > p` with `(p + q)/2` prime. -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ q : ℕ, q.Prime ∧ p < q ∧ ((p + q) / 2).Prime := by
  sorry

end OMA.S_mo_378298
