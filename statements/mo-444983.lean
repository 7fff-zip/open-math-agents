import Mathlib

/-!
# Does counting extensions of standard Young tableaux determine the shape?

Source: https://mathoverflow.net/questions/444983
Credit: Sudharsan Rajendiran

A standard Young tableau of size `n + k` extends one of size `n` if it arises by adding the entries
`n+1, ..., n+k`. Let `f(μ, k)` be the number of SYTs of size `|μ| + k` extending a fixed SYT of
shape `μ` (this does not depend on the chosen tableau). The asker computed `f` for shapes up to
size 10 and observed that `f(μ, ·)` determines `μ` up to transposition, and asks whether this holds
in general. We state the affirmative answer suggested by the computations.

Conventions: shapes are Mathlib's `YoungDiagram`; an extension by `k` entries is the same as a chain
`μ = c 0 ≤ c 1 ≤ ... ≤ c k` of Young diagrams, each with exactly one more cell than the previous one
(the cell of `c (i+1)` not in `c i` holds the entry `|μ| + i + 1`).
-/

namespace OMA.S_mo_444983

/-- `f(μ, k)`: the number of chains of Young diagrams from `μ` adding one cell at a time, `k` times. -/
noncomputable def ext (μ : YoungDiagram) (k : ℕ) : ℕ :=
  {c : Fin (k + 1) → YoungDiagram | c 0 = μ ∧
    ∀ i : Fin k, c i.castSucc ≤ c i.succ ∧
      (c i.succ).cells.card = (c i.castSucc).cells.card + 1}.ncard

theorem main :
    ∀ μ ν : YoungDiagram, (∀ k : ℕ, ext μ k = ext ν k) → ν = μ ∨ ν = μ.transpose := by
  sorry

end OMA.S_mo_444983
