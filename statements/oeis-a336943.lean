import Mathlib

/-!
# Least prime factors of 44745755^4 + 2^(4n+2) (OEIS A336943)

Source: https://oeis.org/A336943
Credit: @jarrettbranch

`a(n)` is the least prime factor of `44745755^4 + 2^(4n+2)`. The comments: *k = 44745755^4 has the
property that k + 2^m is composite for all m. However, it is conjectured that this sequence is
unbounded.*

Conventions:
* The least prime factor is `Nat.minFac`.
* `main` states that the sequence is unbounded.
-/

namespace OMA.S_oeis_a336943

/-- A336943 is unbounded. -/
theorem main : ∀ B : ℕ, ∃ n : ℕ, B < Nat.minFac (44745755 ^ 4 + 2 ^ (4 * n + 2)) := by
  sorry

end OMA.S_oeis_a336943
