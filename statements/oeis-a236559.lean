import Mathlib

namespace OMA.S_oeis_a236559

open CategoryTheory
noncomputable section

abbrev S (n : ℕ) := Equiv.Perm (Fin n)

/-- The complete set of complex irreducible characters, each character included once. -/
def irreducibles (n : ℕ) : Set (S n → ℂ) :=
  {χ | ∃ V : FDRep ℂ (S n), Simple V ∧ V.character=χ}

def C {n : ℕ} (rows : Finset (S n → ℂ)) : Matrix rows (ConjClasses (S n)) ℂ :=
  fun χ c => χ.val (Classical.choose c.exists_rep)

/-- Row of Cᵀ(C entrywise squared) multiplied by the size of its conjugacy class over n!. -/
def A {n : ℕ} (rows : Finset (S n → ℂ)) (c d : ConjClasses (S n)) : ℂ :=
  (c.carrier.ncard:ℂ)/n.factorial * ((C rows).transpose * (C rows).map (fun z => z^2)) c d

/-- The number of odd-length cycles includes all fixed points, as in the cycle partition. -/
def oddParts {n : ℕ} (g : S n) := (g.partition.parts.filter Odd).card
def evenParts {n : ℕ} (g : S n) := (g.partition.parts.filter Even).card

/-- Meeussen's zero rows in the complete symmetric-group character table.
The parity of n selects type EO or OO, and an odd number of even parts forces
every entry in the corresponding row to vanish. -/
def Statement : Prop :=
  ∀ n, ∃ rows : Finset (S n → ℂ), (rows : Set (S n → ℂ))=irreducibles n ∧
    ∀ g : S n, (Even (oddParts g) ↔ Even n) ∧ (Odd (oddParts g) ↔ Odd n) ∧
      (Odd (evenParts g) → ∀ d, A rows (ConjClasses.mk g) d=0)

theorem main : Statement := by sorry

end
end OMA.S_oeis_a236559

