import Mathlib

/-!
# A254459: number of 2n-move closed zebra paths on an unbounded chessboard

Source: https://oeis.org/A254459
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A254459(n) (offset 0) is the number of `2n`-move closed zebra paths on an unbounded chessboard
from a given square to the same square, the zebra being the (fairy chess) leaper `[2,3]`:
1, 8, 168, 5120, 190120, 8039808, ... Equivalently, `a(n)` is the constant term of
`(x^2 y^3 + x^3 y^2 + ... )^(2n)`, the sum being over the 8 zebra moves.

Conjecture (stated in the entry for a general leaper `[r,s]` with `0 < r < s`, `gcd(r,s) = 1`;
for the zebra `r + s` is odd): `a(n) ~ 2^(6n) / ((r^2+s^2)*Pi*n)`, that is,
`a(n) ~ 64^n / (13*Pi*n)`.

Formalization notes:
* A path is a sequence of `2n` moves, each one of the 8 vectors `(±2, ±3)`, `(±3, ±2)`; it is
  closed when the moves sum to zero. `a n` counts these sequences.
* Only the zebra case of the general conjecture is stated, as the asymptotic equivalence of
  real sequences.
-/

namespace OMA.S_oeis_a254459

/-- The eight moves of a zebra. -/
def moves : Finset (ℤ × ℤ) :=
  {(2, 3), (3, 2), (-2, 3), (-3, 2), (2, -3), (3, -2), (-2, -3), (-3, -2)}

/-- A254459(n): the number of closed zebra paths with `2n` moves. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (2 * n) => moves).filter fun w => ∑ i, w i = 0).card

/-- `a(n) ~ 64^n / (13 π n)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (64 : ℝ) ^ n / (13 * Real.pi * (n : ℝ))) := by
  sorry

end OMA.S_oeis_a254459
