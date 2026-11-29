import Mathlib

/-!
# A perfect binary 2-error-correcting code of length 90?

Source: https://mathoverflow.net/questions/263218 (New Perfect 2-bit Error Correction Code).

The asker observes that 1 + 90 + 90 * 89 / 2 = 2 ^ 12, so the sphere-packing bound for binary
codes of length 90 correcting 2 errors is attained with equality, and claims to have found a
perfect 2-error-correcting code Code(90, 2) of length 90.

A binary code C of length n is perfect e-error-correcting when the Hamming balls of radius e
around the codewords partition the whole space, i.e. every word of length n is within Hamming
distance e of exactly one codeword. We formalize the asserted existence of such a code for
n = 90 and e = 2.
-/

namespace OMA.S_mo_263218

/-- The code `C` of length `n` is perfect `e`-error-correcting: every binary word of length `n`
lies within Hamming distance `e` of exactly one codeword. -/
def IsPerfectCode (n e : ℕ) (C : Set (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, ∃! c, c ∈ C ∧ hammingDist x c ≤ e

/-- The asserted perfect binary 2-error-correcting code of length 90 exists. -/
theorem main : ∃ C : Set (Fin 90 → Bool), IsPerfectCode 90 2 C := by sorry

end OMA.S_mo_263218
