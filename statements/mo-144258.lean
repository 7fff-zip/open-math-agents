import Mathlib

namespace OMA.S_mo_144258

open Matrix

/-- Regular semisimple for `2 × 2` matrices: distinct eigenvalues (nonzero discriminant). -/
def RS {R : Type} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) : Prop :=
  X.trace ^ 2 - 4 * X.det ≠ 0

/-- MathOverflow 144258, "On matrices conjugated in a faithful representation"
https://mathoverflow.net/questions/144258

Let `k` be algebraically closed, `O = k[[π]]`, `F = k((π))`, and `G → GL_n` a faithful
representation of a semisimple group. The asker asks: if `A, B ∈ G(O)` are regular semisimple
(in `G(F)`) and `g A g⁻¹ = B` for some `g ∈ GL_n(O)`, must there be `g₁ ∈ G(O)` with
`g₁ A g₁⁻¹ = B`?

We state the asker's claim for the semisimple group `G = SL₂ × SL₂` in its standard faithful
block-diagonal representation `G → GL₄`: `G(O)` consists of the matrices `fromBlocks X 0 0 Y`
with `X, Y ∈ SL₂(O)`, an element `(X, Y)` is regular semisimple iff both `X` and `Y` have nonzero
discriminant `tr² - 4 det` (distinct eigenvalues), `GL₄(O)` is the group of invertible
`4 × 4` matrices over `O` (indexed by `Fin 2 ⊕ Fin 2`), and conjugacy of `(X₁, Y₁)` to
`(X₂, Y₂)` by `(P, Q) ∈ G(O)` is written `P X₁ = X₂ P`, `Q Y₁ = Y₂ Q` (equivalent, as `P, Q`
are invertible). -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin 2) (Fin 2) (PowerSeries k)),
    X₁.det = 1 → Y₁.det = 1 → X₂.det = 1 → Y₂.det = 1 →
    RS X₁ → RS Y₁ → RS X₂ → RS Y₂ →
    (∃ g h : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (PowerSeries k), g * h = 1 ∧ h * g = 1 ∧
      g * fromBlocks X₁ 0 0 Y₁ * h = fromBlocks X₂ 0 0 Y₂) →
    ∃ P Q : Matrix (Fin 2) (Fin 2) (PowerSeries k), P.det = 1 ∧ Q.det = 1 ∧
      P * X₁ = X₂ * P ∧ Q * Y₁ = Y₂ * Q := by
  sorry

end OMA.S_mo_144258

