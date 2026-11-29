import Mathlib

/-!
# Intervals of finite groups versus subgroup lattices

Source: https://mathoverflow.net/questions/242299
Credit: @jarrettbranch

Let `s(n)` be the largest number of subgroups of a group of order `n` (OEIS A018216), and `t(n)` the
largest size of an interval `[H, G]` of subgroups with `|G : H| = n`. The question: *Is there an
integer n such that t(n) > s(n)?* (Alexander Hulpke checked `t(n) = s(n)` for `n ≤ 47`.)

Conventions:
* For finite `G` and `H ≤ G`, the interval `[H, G]` is the set of subgroups `K` with `H ≤ K`.
  `t(n) ≥ s(n)` always (take `H` trivial), so the question is whether `t(n) ≤ s(n)`.
* `main` states the negative answer: every interval `[H, G]` has at most as many elements as the
  subgroup lattice of some group of order `|G : H|`.
-/

namespace OMA.S_mo_242299

/-- The question of mo-242299, in the negative. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  sorry

end OMA.S_mo_242299
