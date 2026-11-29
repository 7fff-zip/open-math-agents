import Mathlib

namespace OMA.S_arxiv_2610_36179

abbrev QuiverMatrix := Matrix (Fin 4) (Fin 4) ℤ

def mutate (B : QuiverMatrix) (k : Fin 4) : QuiverMatrix :=
  fun i j => if i = k ∨ j = k then -B i j else
    B i j + max (B i k) 0 * max (B k j) 0 -
      max (-B i k) 0 * max (-B k j) 0

def runMutations (B : QuiverMatrix) (word : List (Fin 4)) : QuiverMatrix :=
  word.foldl mutate B

def Acyclic (B : QuiverMatrix) : Prop :=
  ∃ rank : Equiv.Perm (Fin 4), ∀ i j, 0 < B i j → rank i < rank j

def height (B : QuiverMatrix) : ℕ :=
  Finset.univ.sup (fun p : Fin 4 × Fin 4 => (B p.1 p.2).natAbs)

/-- Conjecture 5.5, mutation to acyclicity inside the initial height bound. -/
theorem main :
    ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) →
      (∃ word : List (Fin 4), Acyclic (runMutations B word)) →
      ∃ word : List (Fin 4), Acyclic (runMutations B word) ∧
        ∀ t ≤ word.length, height (runMutations B (word.take t)) ≤ height B := by
  sorry

end OMA.S_arxiv_2610_36179
