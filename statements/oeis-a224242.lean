import Mathlib

/-!
# OEIS A224242: k with k^2 XOR (k+1)^2 and k^2 XOR (k-1)^2 both squares

Source: https://oeis.org/A224242

Credit: @max-otc

The sequence lists the k ≥ 0 such that k^2 XOR (k+1)^2 and k^2 XOR (k-1)^2 are both squares (the first term is 0).
The stated claim is the conjunction of two comments: every A059153 term 2^(n+2)*(2^(n+1)-1), n ≥ 0, is in the sequence, and infinitely many terms are not of that form.
For k = 0 the subtraction k-1 is truncated in ℕ, which gives the same truth value as the integer reading.
-/

namespace OMA.S_oeis_a224242

/-- k such that k^2 XOR (k+1)^2 and k^2 XOR (k-1)^2 are both perfect squares. -/
def P (k : ℕ) : Prop :=
  IsSquare (k ^ 2 ^^^ (k + 1) ^ 2) ∧ IsSquare (k ^ 2 ^^^ (k - 1) ^ 2)

instance : DecidablePred P := fun k => by
  unfold P
  infer_instance

theorem main :
    (∀ n : ℕ, P (2 ^ (n + 2) * (2 ^ (n + 1) - 1))) ∧
    Set.Infinite {k : ℕ | P k ∧ ∀ n : ℕ, k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1)} := by
  sorry

end OMA.S_oeis_a224242
