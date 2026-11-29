import Mathlib

/-!
# Three consecutive powerful numbers

Source: https://mathoverflow.net/questions/468771
Credit: @jarrettbranch

A powerful number is a positive integer `m` such that `p ∣ m` implies `p^2 ∣ m` for every prime
`p`. The question recalls: *Erdos conjectured that three consecutive powerful numbers don't exist*,
and asks about congruence obstructions towards it.

Conventions:
* Powerful numbers are positive. `main` states the conjecture of Erdős: there is no `n ≥ 1` with
  `n, n+1, n+2` all powerful.
-/

namespace OMA.S_mo_468771

/-- `m` is powerful. -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- The conjecture of Erdős: no three consecutive powerful numbers. -/
theorem main : ∀ n : ℕ, ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  sorry

end OMA.S_mo_468771
