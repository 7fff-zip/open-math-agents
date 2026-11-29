import Mathlib

/-!
# OEIS A385118: solutions of the Markoff equation modulo n lift to integer solutions

Source: https://oeis.org/A385118
Credit: @Timochouk

A385118(n) is the number of solutions `(x, y, z)` modulo `n` of the Markoff equation

  `x^2 + y^2 + z^2 ≡ 3*x*y*z (mod n)`,

which starts `1, 5, 9, 24, 41, 45, 29, 96, …`. The entry records the conjecture

  every solution mod `p` lifts to an integer solution,

for `p` prime, and refers to the work of Bourgain, Gamburd and Sarnak on this question (strong
approximation for the Markoff equation).

Conventions. A solution mod `p` is a triple `(x, y, z)` in `ZMod p` with
`x^2 + y^2 + z^2 = 3 * x * y * z`. It lifts to an integer solution when there are integers
`a, b, c` with `a^2 + b^2 + c^2 = 3 * a * b * c` whose reductions mod `p` are `x, y, z`. Every
integer solution is allowed, including `(0, 0, 0)` and triples with negative entries. Counting
the solutions of the equation as written here reproduces A385118(1..20) (checked by computer).

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a385118

/-- `(a, b, c)` is an integer solution of the Markoff equation `a^2 + b^2 + c^2 = 3abc`. -/
def IsMarkoff (a b c : ℤ) : Prop := a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- The conjecture of A385118: for every prime `p`, every solution of the Markoff equation in
`ZMod p` is the reduction mod `p` of an integer solution. -/
theorem main : ∀ p : ℕ, p.Prime → ∀ x y z : ZMod p,
    x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    ∃ a b c : ℤ, IsMarkoff a b c ∧ (a : ZMod p) = x ∧ (b : ZMod p) = y ∧ (c : ZMod p) = z := by
  sorry

end OMA.S_oeis_a385118
