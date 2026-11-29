import Mathlib

/-!
# Strengthening of Freiman's theorem (structured covers of A and B)

Source: https://mathoverflow.net/questions/385079

Credit: @max-otc

Claim: for all real C > 0 and ε > 0 there is d such that, in every abelian group G (taken in `Type`), for all finite A, B with |A| = |B| = n and |A+B| ≤ C n, there are d-structured A' ⊇ A, B' ⊇ B with |A'+B'| ≤ (C+ε) n.
Conventions: a generalized AP of dimension d is {a + Σ kᵢ vᵢ : 0 ≤ kᵢ < Nᵢ} with i ranging over Fin d (Nᵢ may be 1, so lower dimension is included). d-structured means a union of d such sets (an empty one is allowed, so 'd or less' is covered). The AP need not be proper. The sumset A+B is written with `Finset.image₂`.
Not stated here: the closing remark about also allowing intersections of arithmetic progressions.
-/

namespace OMA.S_mo_385079

/-- `X` is a generalized arithmetic progression of dimension `d` in `G`. -/
def IsGAP {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ (a : G) (v : Fin d → G) (N : Fin d → ℕ),
    X = {x | ∃ k : Fin d → ℕ, (∀ i, k i < N i) ∧ x = a + ∑ i, k i • v i}

/-- `X` is `d`-structured: a union of `d` generalized APs of dimension `d`. -/
def IsStructured {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ P : Fin d → Set G, (∀ j, IsGAP d (P j)) ∧ X = ⋃ j, P j

theorem main : ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ d : ℕ, ∀ (G : Type) [AddCommGroup G] [DecidableEq G],
    ∀ A B : Finset G, A.card = B.card →
      ((Finset.image₂ (· + ·) A B).card : ℝ) ≤ C * (A.card : ℝ) →
      ∃ A' B' : Finset G, A ⊆ A' ∧ B ⊆ B' ∧ IsStructured d (A' : Set G) ∧
        IsStructured d (B' : Set G) ∧
        ((Finset.image₂ (· + ·) A' B').card : ℝ) ≤ (C + ε) * (A.card : ℝ) := by
  sorry

end OMA.S_mo_385079
