import Mathlib

/-!
# Squares whose digits are a subsequence of the digits of 2^k (OEIS A362001)

Source: https://oeis.org/A362001
Credit: @jarrettbranch

A362001 lists the numbers `k` such that the decimal digits of `k^2` are a subsequence of the
decimal digits of `2^k`. The comments ask: *Does the sequence contain all numbers > 327?*, and
report: *Conjecture is true up to 10^6.*

Conventions:
* Subsequence means `List.Sublist` (not necessarily contiguous). It is stated on the little-endian
  digit lists `Nat.digits 10`, which is equivalent since reversing both lists preserves `Sublist`.
* `main` states the conjecture: every `k > 327` is in the sequence (`327` itself is not).
-/

namespace OMA.S_oeis_a362001

/-- The conjecture of A362001: every `k > 327` is a term. -/
theorem main : ∀ k : ℕ, 327 < k → (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k)) := by
  sorry

end OMA.S_oeis_a362001
