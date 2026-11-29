import Mathlib

/-!
# Derived length is at most the number of codegrees (solvable case)

Source: https://arxiv.org/abs/2107.00735
Credit: @max-otc

Conjecture: for every finite solvable group G, dl(G) ≤ |cod(G)|, where cod(G) is the set of codegrees
|G : Z(χ)| / χ(1) of complex irreducible characters χ, with Z(χ) = {g | |χ(g)| = χ(1)}.
Conventions: irreducible characters are those of simple objects of FDRep ℂ G; the codegree is
taken in ℚ; dl(G) is the least n with derivedSeries G n = ⊥; solvability is stated explicitly
as the existence of n with derivedSeries G n = ⊥.
Not stated here: the partial results proved in the paper.
-/

namespace OMA.S_arxiv_2107_00735

/-- Derived length: least `n` with the `n`-th derived subgroup trivial. -/
noncomputable def dl (G : Type) [Group G] : ℕ :=
  sInf {n : ℕ | derivedSeries G n = ⊥}

/-- The set of codegrees `|G : Z(χ)| / χ(1)` over irreducible complex characters `χ`. -/
def codegrees (G : Type) [Group G] : Set ℚ :=
  {q | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧
    q = (Nat.card G : ℚ) /
      ((Nat.card {g : G // ‖V.character g‖ = (Module.finrank ℂ V : ℝ)} : ℚ) *
        (Module.finrank ℂ V : ℚ))}

/-- For every finite solvable group, `dl G ≤ |cod G|`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard := by
  sorry

end OMA.S_arxiv_2107_00735
