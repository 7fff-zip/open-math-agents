import Mathlib

/-!
# Even solutions of 1/(a²-1) + 1/(b²-1) = 1/(c²-1) + 1/(d²-1)

Source: https://mathoverflow.net/questions/347464
Credit: @jarrettbranch

The question studies integer solutions `a, b, c, d ≥ 2` of
`1/(a^2-1) + 1/(b^2-1) = 1/(c^2-1) + 1/(d^2-1)`, trivial when `{a, b} = {c, d}`, and asks for which
`m` there is a non-trivial solution with `m` dividing `a, b, c, d`. For `m = 3` there is an infinite
family; *so far I haven't found any nontrivial even solutions (i.e., for m=2).*

Conventions:
* The equation is in `ℚ`. Non-trivial means `{a, b} ≠ {c, d}` as multisets, i.e. neither
  `(a, b) = (c, d)` nor `(a, b) = (d, c)`.
* `main` states that there is no non-trivial solution with `a, b, c, d` all even (the case `m = 2`).
  A disproof exhibits one.
-/

namespace OMA.S_mo_347464

/-- No non-trivial solution with `2 ∣ a, b, c, d`. -/
theorem main : ∀ a b c d : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → Even a → Even b → Even c → Even d →
    (1 : ℚ) / (a ^ 2 - 1) + 1 / (b ^ 2 - 1) = 1 / (c ^ 2 - 1) + 1 / (d ^ 2 - 1) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  sorry

end OMA.S_mo_347464
