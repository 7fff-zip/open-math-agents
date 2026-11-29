import Mathlib

/-!
# Orchard-planting problem

Source: https://en.wikipedia.org/wiki/Orchard-planting_problem

The problem asks for `t₃(n)`, the maximum number of 3-point lines (lines through exactly three
of the points) attainable by a configuration of `n` points in the Euclidean plane. Burr,
Grünbaum and Sloane (1974) showed `t₃(n) ≥ ⌊n(n-3)/6⌋ + 1` and conjectured that equality holds
for every `n ≥ 3` except `n = 7, 11, 16, 19`, where sporadic configurations with 6, 16, 37 and
52 lines exist (see https://mathworld.wolfram.com/Orchard-PlantingProblem.html). The source
reports that Green and Tao (2013) proved the matching upper bound `n(n-3)/6 + 1` for all
sufficiently large `n`, so that "for sufficiently large n, the exact value of `t₃(n)` is
known". The open problem is therefore the exact value for every `n`, and the statement is the
Burr–Grünbaum–Sloane conjectured answer, stated for all `n ≥ 3` outside the four exceptions.
The source's table (`t₃(4), …, t₃(14) = 1, 2, 4, 6, 7, 10, 12, 16, 19, 22, 26`) agrees with it,
while `t₃(15)` and `t₃(17)` are still undetermined (OEIS A003035).

Counting lines: two distinct points determine a line, so the lines through exactly three
points of `P` correspond one-to-one to the 3-element subsets `T ⊆ P` that are collinear and
such that no other point of `P` is collinear with `T`. `threePointLines P` counts these.

Credit: @Evyrrun
-/

namespace OMA.S_wp_orchard_planting_problem

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The number of lines through exactly three points of `P`. -/
noncomputable def threePointLines (P : Finset Plane) : ℕ :=
  {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
    ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T}.ncard

theorem main :
    ∀ n : ℕ, 3 ≤ n → n ≠ 7 → n ≠ 11 → n ≠ 16 → n ≠ 19 →
      (∃ P : Finset Plane, P.card = n ∧ threePointLines P = n * (n - 3) / 6 + 1) ∧
        ∀ P : Finset Plane, P.card = n → threePointLines P ≤ n * (n - 3) / 6 + 1 := by
  sorry

end OMA.S_wp_orchard_planting_problem
