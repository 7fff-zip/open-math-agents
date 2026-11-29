import Mathlib

namespace OMA.S_arxiv_2001_06995

def translate {v : ℕ} (a : ZMod v) (B : Finset (ZMod v)) : Finset (ZMod v) :=
  B.map (Equiv.addRight a).toEmbedding

def IsCyclicSteinerTripleSystem {v : ℕ} (blocks : Finset (Finset (ZMod v))) : Prop :=
  (∀ B ∈ blocks, B.card = 3) ∧
  (∀ x y : ZMod v, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) ∧
  ∀ B ∈ blocks, ∀ a : ZMod v, translate a B ∈ blocks

/-- The symmetric disjoint family consists of one representative per translation orbit. -/
def IsSymmetricRepresentativeFamily {v : ℕ} (blocks reps : Finset (Finset (ZMod v))) : Prop :=
  reps ⊆ blocks ∧
  (∀ B ∈ blocks, ∃! R, R ∈ reps ∧ ∃ a : ZMod v, translate a R = B) ∧
  (∀ B ∈ reps, ∀ C ∈ reps, B ≠ C → Disjoint B C) ∧
  (∀ B ∈ reps, (0 : ZMod v) ∉ B) ∧
  ∀ B ∈ reps, ∀ C ∈ reps, ∀ x ∈ B, -x ∉ C

/-- Conjecture 4, the strong form of Novák's cyclic Steiner triple system conjecture. -/
theorem main :
    ∀ v : ℕ, v % 6 = 1 → ∀ blocks : Finset (Finset (ZMod v)),
      IsCyclicSteinerTripleSystem blocks →
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps := by
  sorry

end OMA.S_arxiv_2001_06995
