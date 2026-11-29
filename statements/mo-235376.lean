import Mathlib

/-!
# Subnormal series that cycle

Source: https://mathoverflow.net/questions/235376

Question (MathOverflow 235376, first part). Can a group `G` have an infinite subnormal series
`G = G_0 ▷ G_1 ▷ G_2 ▷ ⋯` (each term a proper normal subgroup of the previous one) which cycles,
that is, `G_{i+k} ≅ G_i` for all `i`, for some `k > 1`?

`main` states the answer: yes. There are a group `G`, a strictly decreasing chain of subgroups
`G_0 = G > G_1 > G_2 > ⋯` with each `G_{i+1}` normal in `G_i`, and a period `k > 1` such that
`G_{i+k} ≅ G_i` for every `i`, while no two consecutive terms `G_{i+1}`, `G_i` are isomorphic
(so the series does not merely have period one).

The second part of the question (the same for the derived series) is not formalized here.
-/

namespace OMA.S_mo_235376

/-- A subnormal series cycling with a period `k > 1`, whose consecutive terms are never
isomorphic. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (H : ℕ → Subgroup G) (k : ℕ),
      1 < k ∧ H 0 = ⊤ ∧ (∀ i, H (i + 1) < H i) ∧
      (∀ i, ((H (i + 1)).subgroupOf (H i)).Normal) ∧
      (∀ i, Nonempty (H (i + k) ≃* H i)) ∧
      (∀ i, IsEmpty (H (i + 1) ≃* H i)) := by
  sorry

end OMA.S_mo_235376
