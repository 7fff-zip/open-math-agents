import Mathlib

/-!
# Proportions of solutions of x^n = 1 in finite groups

Source: https://mathoverflow.net/questions/376510

Question (MathOverflow 376510). For a finite group `G` and a positive integer `n` let
`X_n(G) = {x ∈ G : x ^ n = 1}` and let `J_n` be the set of all ratios `|X_n(G)| / |G|` as `G`
ranges over the finite groups. Does there exist a positive integer `n` such that
`J_n = ℚ ∩ [0, 1]`?

`main` states the answer: no. For every positive integer `n` the set `J_n` differs from
`ℚ ∩ [0, 1]`.
-/

namespace OMA.S_mo_376510

/-- The set `J_n` of ratios `|{x ∈ G : x ^ n = 1}| / |G|` over all finite groups `G`. -/
def J (n : ℕ) : Set ℚ :=
  {r | ∃ (G : Type) (_ : Group G) (_ : Finite G),
    r = (Nat.card {x : G // x ^ n = 1} : ℚ) / (Nat.card G : ℚ)}

/-- For no positive integer `n` is `J_n` equal to `ℚ ∩ [0, 1]`. -/
theorem main : ∀ n : ℕ, 0 < n → J n ≠ {r : ℚ | 0 ≤ r ∧ r ≤ 1} := by
  sorry

end OMA.S_mo_376510
