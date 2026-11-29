import Mathlib

namespace OMA.S_arxiv_2512_08168

/-- The standard parabolic subgroup attached to a set of simple indices. -/
def Parabolic {I W : Type} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (J : Set I) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

/-- The support and left-descent criterion of Definition 2.1. -/
def IsBPAt {I W : Type} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (w : W) (J : Set I) : Prop :=
  ∃ u v : W, w = u * v ∧ v ∈ Parabolic cs J ∧
    (∀ x ∈ Parabolic cs J, cs.length u ≤ cs.length (u * x)) ∧
    ∀ i ∈ J, (∃ word : List I, cs.IsReduced word ∧ cs.wordProd word = u ∧ i ∈ word) →
      cs.length (cs.simple i * v) < cs.length v

/-- Conjecture 1.3, closure of Billey–Postnikov subsets in any Coxeter system. -/
theorem main :
    ∀ (I W : Type) [Group W] (M : CoxeterMatrix I) (cs : CoxeterSystem M W)
      (w : W) (J K : Set I),
      IsBPAt cs w J → IsBPAt cs w K → IsBPAt cs w (J ∩ K) ∧ IsBPAt cs w (J ∪ K) := by
  sorry

end OMA.S_arxiv_2512_08168
