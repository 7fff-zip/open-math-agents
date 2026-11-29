import Mathlib

/-!
# Generalized bases of finite groups (p-bases of size 2)

Source: https://arxiv.org/abs/2103.04040
Credit: @max-otc

Conjecture: for every finite group G and every prime p there is a p-base of size 2. A p-base is a subset Δ of G that generates a p-group and whose centralizer C_G(Δ) is p-nilpotent (has a normal p-complement).
Conventions: 'size 2' is read as size at most 2, so the trivial group is covered. The p-complement of H is a normal subgroup N of H with p not dividing |N| and index of N a power of p.
Not stated here: the proved results (size 3 for p-solvable groups), and the block and fusion system generalizations.
-/

namespace OMA.S_arxiv_2103_04040

/-- A group H is p-nilpotent if it has a normal p-complement. -/
def IsPNilpotent (p : ℕ) (H : Type) [Group H] : Prop :=
  ∃ N : Subgroup H, N.Normal ∧ ¬ p ∣ Nat.card N ∧ ∃ k : ℕ, N.index = p ^ k

/-- Δ is a p-base of G: it generates a p-group and its centralizer is p-nilpotent. -/
def IsPBase (p : ℕ) {G : Type} [Group G] (Δ : Finset G) : Prop :=
  IsPGroup p (Subgroup.closure (Δ : Set G)) ∧
    IsPNilpotent p (Subgroup.centralizer (Δ : Set G))

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase p Δ := by
  sorry

end OMA.S_arxiv_2103_04040
