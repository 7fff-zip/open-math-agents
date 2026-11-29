import Mathlib

/-!
# Odd n with equal binary digit sums of n and n^2 (OEIS A261593)

Source: https://oeis.org/A261593
Credit: @jarrettbranch

A261593 lists the odd `n` such that the binary digit sums of `n` and `n^2` both equal `12`; this
sequence is known to be infinite (Hare, Laishram and Stoll). The comments: *12 is the least constant
for which the associated sequence is known to be infinite. 1 through 8 make finite sequences, the
sequences with 9 and 10 are conjectured finite, and the sequence with 11 is unknown.*

Conventions:
* `s₂` is the binary digit sum `(Nat.digits 2 n).sum`.
* `main` states the conjecture for `k = 9` and `k = 10`: there are only finitely many odd `n` with
  `s₂(n) = s₂(n^2) = k`.
-/

namespace OMA.S_oeis_a261593

/-- The binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The sequences with `9` and `10` are finite. -/
theorem main : ∀ k : ℕ, k = 9 ∨ k = 10 → {n : ℕ | Odd n ∧ s2 n = k ∧ s2 (n ^ 2) = k}.Finite := by
  sorry

end OMA.S_oeis_a261593
