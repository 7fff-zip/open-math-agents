import Mathlib

/-!
# Sequenceability conjecture for subsets of abelian groups

Source: https://arxiv.org/abs/2203.16658
Credit: @max-otc

Claim: every finite subset of an abelian group that does not contain 0 is sequenceable.
A finite subset S is sequenceable if its elements can be ordered as (x_1, ..., x_k) so that the
partial sums y_0 = 0, y_i = x_1 + ... + x_i are distinct, except that y_k = y_0 = 0 is allowed.
Conventions: the ordering is a list without duplicates whose members are exactly the elements
of S; groups are taken in Type; only finite subsets are considered, since an ordering is required.
-/

namespace OMA.S_arxiv_2203_16658

/-- A finite subset `S` of an additive group is sequenceable: some duplicate-free ordering `l`
of `S` has partial sums `(l.take i).sum` for `i = 0..k` that are distinct, except possibly the
pair `(0, k)`. -/
def Sequenceable {G : Type} [AddCommGroup G] (S : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
    ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length

theorem main : ∀ (G : Type) [AddCommGroup G] (S : Finset G), (0 : G) ∉ S → Sequenceable S := by
  sorry

end OMA.S_arxiv_2203_16658
