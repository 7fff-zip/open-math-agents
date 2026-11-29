import Mathlib

/-!
# OEIS A163951: functions on a finite set whose composition powers end in a 2-cycle

Source: https://oeis.org/A163951
Credit: Sudharsan Rajendiran

A163951(n) is the number of functions on {1, ..., n} for which the sequence of composition powers
f, f∘f, f∘f∘f, ... ends in a cycle of length 2. The OEIS entry remarks that the number of functions
on {1, ..., n} for which the sequence of composition powers ends in a fixed point gives the terms
(n+1)^(n-1), and that this is to be seen as a conjecture. We state that conjecture.

Conventions: functions are `f : Fin n → Fin n`; the sequence of composition powers ends in a fixed
point iff it is eventually constant, i.e. `∃ k, f^[k + 1] = f^[k]`. The formula is stated for all
n, with truncated subtraction in the exponent (for n = 0 both sides are 1).
-/

namespace OMA.S_oeis_a163951

open Classical in
/-- The number of self-maps of `Fin n` whose sequence of composition powers is eventually constant. -/
noncomputable def fixCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin n => ∃ k : ℕ, f^[k + 1] = f^[k]).card

theorem main : ∀ n : ℕ, fixCount n = (n + 1) ^ (n - 1) := by
  sorry

end OMA.S_oeis_a163951
