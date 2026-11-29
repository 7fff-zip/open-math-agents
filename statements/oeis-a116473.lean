import Mathlib

/-!
# OEIS A116473: Number of partitions with exactly n subpartitions

Source: https://oeis.org/A116473
Credit: Sudharsan Rajendiran

A116473(n) (offset 1) is the number of integer partitions (of any size, including the empty
partition) that have exactly `n` subpartitions. Franklin T. Adams-Watters conjectured that
`lim_{n → ∞} a(n) = ∞`; we state this. (The entry also asserts `a(n) > 2` for `n > 8`; that remark
is not part of the stated conjecture.)

Conventions: following A115728/A115729, a subpartition of a partition `P` is a partition `Q`
(possibly empty) whose parts, both in decreasing order, satisfy `Q_i ≤ P_i`; equivalently the
Young diagram of `Q` is contained in that of `P`. We use Mathlib's `YoungDiagram` with its order
`≤` (containment of cells), so the subpartitions of `μ` are the `ν ≤ μ`, and the empty partition
is `⊥`. (Partitions with exactly 1, 2, 3 subpartitions: `∅`; `[1]`; `[2]`, `[1,1]`, matching
`a(1), a(2), a(3) = 1, 1, 2`.) Each `μ` with `k` cells has at least `k + 1` subpartitions, so all
sets counted are finite.
-/

namespace OMA.S_oeis_a116473

/-- The number of subpartitions of `μ`: the Young diagrams contained in `μ`. -/
noncomputable def numSub (μ : YoungDiagram) : ℕ := Set.ncard {ν : YoungDiagram | ν ≤ μ}

/-- A116473(n): the number of partitions with exactly `n` subpartitions. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {μ : YoungDiagram | numSub μ = n}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a116473
