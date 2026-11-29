import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2610_34772

abbrev Coeff := RatFunc ℚ
abbrev SymmetricPolynomial (n : ℕ) := MvPolynomial (Fin n) Coeff
abbrev Cell (μ : YoungDiagram) := {c : ℕ × ℕ // c ∈ μ.cells}
abbrev Filling (μ : YoungDiagram) := Cell μ → Fin μ.card

noncomputable def q : Coeff := RatFunc.X

def Attacks {μ : YoungDiagram} (u v : Cell μ) : Prop :=
  (u.val.1 = v.val.1 ∧ u.val.2 < v.val.2) ∨
    (v.val.1 + 1 = u.val.1 ∧ v.val.2 < u.val.2)

noncomputable def descents {μ : YoungDiagram} (f : Filling μ) : Finset (Cell μ) := by
  classical
  exact Finset.univ.filter fun u => ∃ v : Cell μ,
    v.val.1 + 1 = u.val.1 ∧ v.val.2 = u.val.2 ∧ f v < f u

noncomputable def inv {μ : YoungDiagram} (f : Filling μ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Cell μ × Cell μ)).filter
    (fun p => Attacks p.1 p.2 ∧ f p.2 < f p.1)).card -
      ∑ u ∈ descents f, (μ.rowLen u.val.1 - u.val.2 - 1)

noncomputable def maj {μ : YoungDiagram} (f : Filling μ) : ℕ :=
  ∑ u ∈ descents f, (μ.colLen u.val.2 - u.val.1)

noncomputable def modified (μ : YoungDiagram) (k : ℕ) : SymmetricPolynomial μ.card := by
  classical
  exact ∑ f : Filling μ, MvPolynomial.C (q ^ (inv f + k * maj f)) *
    ∏ u : Cell μ, MvPolynomial.X (f u)

noncomputable def plethysticFactor {n : ℕ} (k : ℕ) (ν : n.Partition) : Coeff :=
  (ν.parts.map fun r => q ^ (k * r) - 1).prod

noncomputable def coefficientValue (b : Polynomial ℕ) : Coeff :=
  b.eval₂ (Nat.castRingHom Coeff) q

/-- Conjecture 1.1, elementary positivity of the normalized integral form. -/
theorem main :
    ∀ (μ : YoungDiagram) (k : ℕ), 0 < k →
      let n := μ.card
      ∃ (a : n.Partition → Coeff) (b : n.Partition → Polynomial ℕ),
        modified μ k =
          (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν) * MvPolynomial.psumPart (Fin n) Coeff ν) ∧
        (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν * plethysticFactor k ν) *
          MvPolynomial.psumPart (Fin n) Coeff ν) =
          MvPolynomial.C (σ := Fin n) ((q - 1) ^ n) *
            ∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin n) Coeff ν := by
  sorry

end OMA.S_arxiv_2610_34772
