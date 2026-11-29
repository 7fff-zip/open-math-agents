import Mathlib

namespace OMA.S_mo_268529

open scoped Pointwise

/-- For each possible choice of lifts of the observations, form all products of at most
`|G|` lifts. Inserting the identity lets a shorter product be padded to that length. -/
def polynomialTest {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq P]
    (label : G → P) {k : ℕ} (observed : Fin k → P) : Bool :=
  decide (∀ lifts : Fin k → G, (∀ i, label (lifts i) = observed i) →
    (insert 1 (Finset.univ.image lifts)) ^ Fintype.card G = Finset.univ)

/-- For any finite matrix group, the finite product test accepts exactly when the
observed characteristic polynomials force the sampled subgroup to be the whole group.
This includes the defining representation of Sp₄(𝔽₅). In general even observing the
entire spectrum need not suffice, as witnessed in the defining representation of SL₂(𝔽₅). -/
theorem main :
    (∀ (G F n : Type) [Group G] [Fintype G] [DecidableEq G] [Field F] [Fintype F]
        [DecidableEq F] [Fintype n] [DecidableEq n]
        (ρ : G →* Matrix n n F) (k : ℕ) (p : Fin k → Polynomial F),
      polynomialTest (fun g => (ρ g).charpoly) p = true ↔
        ∀ H : Subgroup G, (∀ i, ∃ g ∈ H, (ρ g).charpoly = p i) → H = ⊤) ∧
    (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)), H ≠ ⊤ ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
        ∃ h ∈ H, h.1.charpoly = g.1.charpoly) := by sorry

end OMA.S_mo_268529
