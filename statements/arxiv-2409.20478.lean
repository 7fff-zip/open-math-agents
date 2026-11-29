import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2409_20478

abbrev PairColor := {s : Finset ℕ // s.card = 2}

def kneser : SimpleGraph PairColor where
  Adj a b := Disjoint a.val b.val
  symm := by
    constructor
    intro a b h
    exact h.symm
  loopless := by
    constructor
    intro a h
    have he : a.val = ∅ := (Finset.disjoint_self_iff_empty a.val).mp h
    have hc := a.property
    rw [he, Finset.card_empty] at hc
    omega

noncomputable def kneserChromatic {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPowerSeries PairColor ℕ :=
  fun e => {f : G →g kneser | (∑ v : Fin n, Finsupp.single (f v) 1) = e}.ncard

/-- Theorem 1.5, completeness of the two-subset Kneser chromatic function for trees. -/
theorem main :
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      G.IsTree → H.IsTree →
        (kneserChromatic G = kneserChromatic H ↔ Nonempty (G ≃g H)) := by
  sorry

end OMA.S_arxiv_2409_20478
