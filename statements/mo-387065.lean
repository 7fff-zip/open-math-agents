import Mathlib

namespace OMA.S_mo_387065

def IsFactor {n : ℕ} (E F : Finset (Sym2 (Fin n))) (d : ℕ) : Prop :=
  F ⊆ E ∧ ∀ v : Fin n, (F.filter (fun e => v ∈ e)).card = d

def edgeWeight {n : ℕ} (w : Sym2 (Fin n) → ℝ) (F : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ F, w e

/-- A spanning cycle cover of a cubic simple graph is a spanning
2-factor. Its complement is a maximum-weight perfect matching exactly
when the cover has minimum weight. Edges of that matching can be deleted
in any order while preserving the cover.
Source: https://mathoverflow.net/questions/387065 -/
theorem main :
    ∀ (n : ℕ) (E : Finset (Sym2 (Fin n))) (w : Sym2 (Fin n) → ℝ),
      (∀ e ∈ E, ¬e.IsDiag) → IsFactor E E 3 →
      ∀ C : Finset (Sym2 (Fin n)), IsFactor E C 2 →
        ((∀ C', IsFactor E C' 2 → edgeWeight w C ≤ edgeWeight w C') ↔
          IsFactor E (E \ C) 1 ∧
            (∀ M, IsFactor E M 1 → edgeWeight w M ≤ edgeWeight w (E \ C)) ∧
            (∀ D ⊆ E \ C, C ⊆ E \ D)) := by
  sorry

end OMA.S_mo_387065
