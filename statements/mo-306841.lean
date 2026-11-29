import Mathlib

/-!
# No palindrome at the start of the Möbius sequence

Source: https://mathoverflow.net/questions/306841
Credit: @jarrettbranch

Let `M = (μ(1), μ(2), …) = (1, -1, -1, 0, -1, 1, -1, 0, …)`. Palindromes occur in `M` with a free
starting point, but *the existence of a palindrome of any length greater than 1 beginning at n=1
seems far fetched. Can it be proved that none exists?* (The further questions are not formalized.)

Conventions:
* A palindrome of length `L` beginning at `n = 1` means `μ(1 + i) = μ(L - i)` for all `i < L`.
* `main` states that there is none with `L ≥ 2`.
-/

namespace OMA.S_mo_306841

/-- No initial segment of length `≥ 2` of the Möbius sequence is a palindrome. -/
theorem main : ∀ L : ℕ, 2 ≤ L →
    ¬ ∀ i < L, ArithmeticFunction.moebius (1 + i) = ArithmeticFunction.moebius (L - i) := by
  sorry

end OMA.S_mo_306841
