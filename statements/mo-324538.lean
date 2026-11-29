import Mathlib

/-!
# Is every group a subgroup of a centerless group with the same prime orders?

Source: https://mathoverflow.net/questions/324538

Status: MathOverflow 324538 had no answers in the catalogue snapshot. `main` states the
affirmative answer to the question.

Question (MathOverflow 324538, 2019; CC BY-SA 4.0). Suppose `G` is a group. Is `G` a subgroup of
some group `H` such that:
* `H` is centerless;
* if `h ∈ H` is an element of prime order `p`, then there is also some `g ∈ G` of order `p`?
In other words, does any group embed in a centerless group without introducing an element of a
new prime order?

Formalization notes:
* "`G` is a subgroup of `H`" is read as: there is an injective group homomorphism `G →* H`.
* "Centerless" means that the center of `H` is trivial.
* `H` is taken in the same universe as `G`.
-/

namespace OMA.S_mo_324538

universe u

/-- Every group embeds in a centerless group all of whose prime element orders already occur
in the original group. -/
theorem main : ∀ (G : Type u) [Group G], ∃ (H : Type u) (_ : Group H) (ι : G →* H),
    Function.Injective ι ∧ Subgroup.center H = ⊥ ∧
    ∀ (p : ℕ) (h : H), p.Prime → orderOf h = p → ∃ g : G, orderOf g = p := by
  sorry

end OMA.S_mo_324538
