import Mathlib

/-!
# The second Hardy–Littlewood conjecture π(m+n) ≤ π(m) + π(n)

Source: https://mathoverflow.net/questions/30590
Credit: @jarrettbranch

The question: *in 1923 Hardy and Littlewood proposed the conjecture π(m+n) ≤ π(m) + π(n). Is there
any progress towards solving this conjecture?*

Conventions:
* `π = Nat.primeCounting`. The conjecture is for integers `m, n ≥ 2` (for `m = 1` it fails at once:
  `π(1 + 2) = 2 > π(1) + π(2) = 1`).
* `main` states the conjecture (widely believed to be false, as it is incompatible with the prime
  `k`-tuples conjecture).
-/

namespace OMA.S_mo_30590

/-- The second Hardy–Littlewood conjecture. -/
theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n := by
  sorry

end OMA.S_mo_30590
