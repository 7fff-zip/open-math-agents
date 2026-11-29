import Mathlib

/-!
# Irreducibility of trinomials over number fields

Source: https://mathoverflow.net/questions/139958

Credit: @max-otc

Claim: for every number field K and every nonzero α in K, there is an integer n > 1 such that
the polynomial x^n + x + α^n is irreducible in K[x].
Conventions: K ranges over number fields in Type (fields that are finite extensions of ℚ).
The asker does not state an expected answer, so the claim is stated as asked: the answer is yes.
-/

namespace OMA.S_mo_139958

open Polynomial

theorem main : ∀ (K : Type) [Field K] [NumberField K] (α : K), α ≠ 0 →
    ∃ n : ℕ, 1 < n ∧ Irreducible ((X : K[X]) ^ n + X + C (α ^ n)) := by
  sorry

end OMA.S_mo_139958
