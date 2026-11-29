import Mathlib

/-!
# Ramanujan bound as a symmetric polynomial inequality

For q >= 0 and a real number lambda, the Ramanujan eigenvalue condition
q + 1 - 2 sqrt q <= lambda <= q + 1 + 2 sqrt q is equivalent to the polynomial inequality
lambda^2 + q^2 - 2 lambda q - 2 lambda - 2 q + 1 <= 0, and this polynomial is symmetric in
lambda and q. This formalizes the algebraic manipulation and the symmetry observation stated
in the question (not the graph-theoretic part or any conceptual explanation of the symmetry).

Source: https://mathoverflow.net/questions/427973
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_427973

theorem main : (∀ q l : ℝ, 0 ≤ q →
      ((q + 1 - 2 * Real.sqrt q ≤ l ∧ l ≤ q + 1 + 2 * Real.sqrt q) ↔
        l ^ 2 + q ^ 2 - 2 * l * q - 2 * l - 2 * q + 1 ≤ 0)) ∧
    (∀ q l : ℝ, l ^ 2 + q ^ 2 - 2 * l * q - 2 * l - 2 * q + 1 =
        q ^ 2 + l ^ 2 - 2 * q * l - 2 * q - 2 * l + 1) := by sorry

end OMA.S_mo_427973
