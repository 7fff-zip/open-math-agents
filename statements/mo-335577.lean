import Mathlib

/-!
# An "amicable" pair of finite groups of opposite parity

Source: https://mathoverflow.net/questions/335577
Credit: @jarrettbranch

Let `σ(G)` be the sum of the orders of all normal subgroups of a finite group `G`. The question:
*Do there exist two finite groups H and K such, that σ(H) = |H| + |K| = σ(K), |H| is even and |K| is
odd?* (For cyclic groups this is an even–odd amicable pair, whose existence is open.)

Conventions:
* Groups are finite, given as types; `σ(G) = Σ_{N ⊴ G} |N|`.
* `main` states existence. A disproof shows no such pair exists.
-/

namespace OMA.S_mo_335577

/-- `σ(G)`: the sum of the orders of the normal subgroups of `G`. -/
noncomputable def σ (G : Type) [Group G] : ℕ :=
  ∑ᶠ N : {N : Subgroup G // N.Normal}, Nat.card N.1

/-- The question of mo-335577, stated as existence. -/
theorem main : ∃ (H K : Type) (_ : Group H) (_ : Group K), Finite H ∧ Finite K ∧
    Even (Nat.card H) ∧ Odd (Nat.card K) ∧ σ H = Nat.card H + Nat.card K ∧
    σ K = Nat.card H + Nat.card K := by
  sorry

end OMA.S_mo_335577
