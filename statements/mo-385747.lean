import Mathlib

/-!
# Convergence of digital rivers

Source: https://mathoverflow.net/questions/385747
Credit: @jarrettbranch

In a (digital) river, the number following `n` is `n` plus the decimal digit sum of `n`; `river k`
is the sequence starting at `k > 0`, and two rivers meet when they have a term in common. The
question asks for a proof of the claim (from a 1999 British Informatics Olympiad problem): *All
rivers eventually meet river 1, river 3 or river 9.*

Conventions:
* `f n = n + (digit sum of n)`; the terms of `river k` are `f^[i] k`, `i ≥ 0`.
* `main` states the claim. (Checked for `k < 2·10^4`.)
-/

namespace OMA.S_mo_385747

/-- The successor in a digital river. -/
def f (n : ℕ) : ℕ := n + (Nat.digits 10 n).sum

/-- Every river meets river 1, river 3 or river 9. -/
theorem main : ∀ k : ℕ, 0 < k → ∃ m ∈ ({1, 3, 9} : Finset ℕ), ∃ i j : ℕ, f^[i] k = f^[j] m := by
  sorry

end OMA.S_mo_385747
