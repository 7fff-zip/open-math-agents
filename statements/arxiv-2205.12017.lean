import Mathlib

/-!
# Sequenceability of subsets of abelian groups

Source: arXiv:2205.12017
Credit: @jarrettbranch

A subset `A` of an abelian group is sequenceable if its elements can be ordered `(a_1, …, a_k)` so
that the partial sums `s_0 = 0, s_i = a_1 + ⋯ + a_i` are distinct, except that possibly
`s_k = s_0 = 0`. The paper recalls the conjecture (combining earlier conjectures and questions)
*that if a subset of an abelian group does not contain 0 then it is sequenceable.*

Conventions:
* Subsets are finite (`Finset G`); `G` is any additive commutative group.
* An ordering is a duplicate-free list `l` with `l.toFinset = A`; `s_i = (l.take i).sum`.
-/

namespace OMA.S_arxiv_2205_12017

/-- `A` is sequenceable. -/
def Sequenceable {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j, i < j → j ≤ l.length →
    (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length

/-- The sequenceability conjecture recalled in arXiv:2205.12017. -/
theorem main : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
    Sequenceable A := by
  sorry

end OMA.S_arxiv_2205_12017
