import Mathlib

/-!
# Maximum number of turns of a Hamiltonian path in the n × n grid

Source: https://mathoverflow.net/questions/72699
Credit: Sudharsan Rajendiran

The asker conjectures that the maximum number of turns of a Hamiltonian path in the `n × n` square
grid is `n^2 - n` for even `n` and `n^2 - n - 1` for odd `n`. (An answer constructs paths attaining
these values; the upper bound is the open part.) We state the conjecture for `n ≥ 2` (for `n = 1` the
formula gives `-1` while the only path has no turns).

Conventions: grid points are `(x, y) ∈ ℤ × ℤ` with `0 ≤ x, y < n`. A Hamiltonian path is a list of grid
points without repetition, of length `n^2` (so it visits every point), whose consecutive points are at
Manhattan distance `1`. A turn is an interior position `i + 1` where the step direction changes, that
is `v (i+2) - v (i+1) ≠ v (i+1) - v i`.
-/

namespace OMA.S_mo_72699

/-- A point of the `n × n` grid. -/
def InGrid (n : ℕ) (v : ℤ × ℤ) : Prop := 0 ≤ v.1 ∧ v.1 < n ∧ 0 ≤ v.2 ∧ v.2 < n

/-- A Hamiltonian path of the `n × n` grid graph, as a list of points. -/
def IsHamPath (n : ℕ) (l : List (ℤ × ℤ)) : Prop :=
  l.Nodup ∧ l.length = n ^ 2 ∧ (∀ v ∈ l, InGrid n v) ∧
    List.Chain' (fun u v => |u.1 - v.1| + |u.2 - v.2| = 1) l

/-- The number of turns of a path. -/
def turns (l : List (ℤ × ℤ)) : ℕ :=
  ((Finset.range (l.length - 2)).filter fun i =>
    l.getD (i + 2) 0 - l.getD (i + 1) 0 ≠ l.getD (i + 1) 0 - l.getD i 0).card

/-- The conjectured maximum: `n^2 - n` for even `n`, `n^2 - n - 1` for odd `n`. -/
def f (n : ℕ) : ℕ := if Even n then n ^ 2 - n else n ^ 2 - n - 1

theorem main :
    ∀ n : ℕ, 2 ≤ n → IsGreatest {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t} (f n) := by
  sorry

end OMA.S_mo_72699
