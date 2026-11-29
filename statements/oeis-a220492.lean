import Mathlib

/-!
# OEIS A220492: primes between consecutive quarter-squares

Source: https://oeis.org/A220492
Credit: @max-otc

a(n) is the number of primes p with Q(n) < p ≤ Q(n+1), where Q(n) = floor(n^2/4) (A002620).
The claim stated is the comment 'It appears that a(n) > 0 if n > 1', i.e. every such interval
for n ≥ 2 contains a prime. Offset 0, and n ranges over all naturals with n ≥ 2.
Not stated here: the remark that this is 'apparently equivalent' to Oppermann's conjecture
(not a precise claim), and the Ulam spiral interpretation.
-/

namespace OMA.S_oeis_a220492

/-- Quarter-squares Q(n) = floor(n^2/4). -/
def Q (n : ℕ) : ℕ := n ^ 2 / 4

/-- A220492: number of primes p with Q(n) < p ≤ Q(n+1). -/
def a (n : ℕ) : ℕ := ((Finset.Ioc (Q n) (Q (n + 1))).filter Nat.Prime).card

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a220492
