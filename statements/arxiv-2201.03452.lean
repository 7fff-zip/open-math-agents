import Mathlib

/-!
# Lights Out grids of nullity 2

Source: arXiv:2201.03452
Credit: @jarrettbranch

In Lights Out on a graph, clicking a vertex toggles it and its neighbours; on the `n × n` grid the
moves are the columns of the matrix `A + I` over `GF(2)` (`A` the adjacency matrix of the grid), and
the nullity of the grid is the nullity of `A + I`. The paper conjectures: *all nullity 2 grids are of
size (6k - 1) × (6k - 1).*

Conventions:
* Square `n × n` grids, with cells `Fin n × Fin n`; two cells are adjacent when they differ by one in
  exactly one coordinate. The nullity is `n^2 - rank (A + I)` over `ZMod 2`.
* `main`: if the nullity is `2` then `n = 6k - 1` for some `k ≥ 1`, i.e. `n % 6 = 5`. (Nullity 2
  occurs for `n = 5, 17, 41, 53` below `72`.)
-/

namespace OMA.S_arxiv_2201_03452

/-- The Lights Out matrix `A + I` of the `n × n` grid over `GF(2)`. -/
def M (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 2) := fun c d =>
  if c = d ∨ (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
      (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val)) then 1 else 0

/-- The conjecture of arXiv:2201.03452. -/
theorem main : ∀ n : ℕ, n ^ 2 - (M n).rank = 2 → n % 6 = 5 := by
  sorry

end OMA.S_arxiv_2201_03452
