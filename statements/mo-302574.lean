import Mathlib

/-!
# Is this condition equivalent to being a matroid quotient?

Source: https://mathoverflow.net/questions/302574
Credit: @koolkao

## The problem (as the source states it)

Here is the condition, which arose in contemplating polytopes associated to matroid quotients:

> Let $M$ and $N$ be matroids on $E$. If $X \subseteq Y \subseteq E$ such that $X$ is independent
> in $N$ and $Y$ is spanning in $M$, then $X$ is independent in $M$ and $Y$ is spanning in $N$.

If $M \to N$ is a matroid quotient, then this condition does hold. [The asker proves this.]
[Title:] Is this condition equivalent to being a matroid quotient?

## Formalization notes

* The asker proves "quotient ⇒ condition" in the post, so the open part of the "equivalent?"
  question is "condition ⇒ quotient". The answer is no (answer 512204), so `main` is the negation
  of: for every type `α` and matroids `M`, `N` on a common finite ground set `M.E = N.E`, the
  condition is equivalent to `N` being a quotient of `M` (it fails because the condition does not
  imply the quotient property).
* "Matroids on `E`": Mathlib `Matroid α` with ground sets `M.E = N.E`. Finiteness of the ground
  set is assumed (`M.E.Finite`); this only makes the universal claim weaker, so its negation
  stronger.
* Independent / spanning are Mathlib's `Matroid.Indep` / `Matroid.Spanning`. The hypothesis
  `X ⊆ Y ⊆ E` is kept literally.
* The post does not define "quotient" beyond the arrow `M → N` and a basis-exchange criterion. We
  use the standard definition: `N` is a quotient of `M` (written `M → N`) iff every flat of `N`
  is a flat of `M` (Mathlib `Matroid.IsFlat`).
-/

namespace OMA.S_mo_302574

/-- The asker's condition: whenever `X ⊆ Y ⊆ E`, `X` independent in `N` and `Y` spanning in `M`,
then `X` is independent in `M` and `Y` is spanning in `N`. -/
def Condition {α : Type} (M N : Matroid α) : Prop :=
  ∀ X Y : Set α, X ⊆ Y → Y ⊆ M.E → N.Indep X → M.Spanning Y → M.Indep X ∧ N.Spanning Y

/-- `N` is a quotient of `M` (`M → N`): every flat of `N` is a flat of `M`. -/
def IsQuotient {α : Type} (M N : Matroid α) : Prop :=
  ∀ F : Set α, N.IsFlat F → M.IsFlat F

/-- The condition does not imply that `N` is a quotient of `M`. -/
theorem main : ¬ ∀ (α : Type) (M N : Matroid α), M.E = N.E → M.E.Finite →
    (Condition M N ↔ IsQuotient M N) := by
  sorry

end OMA.S_mo_302574
