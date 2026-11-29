import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2608_21507

abbrev SingleSpace := (Fin 30 → ℝ) × ℝ
abbrev SingleLattice := (Fin 30 → ℤ) × ℤ
abbrev Space := SingleSpace × SingleSpace
abbrev LatticePoint := SingleLattice × SingleLattice

noncomputable def generator (i : Fin 30) (j : Fin 2) : SingleSpace :=
  (fun k => (if k = i then 1 else 0) + (if k = i + 1 then 1 else 0),
    (if i = 0 then 332 else 0) + (j.val : ℝ))

noncomputable def Q : Set SingleSpace :=
  convexHull ℝ {x | ∃ (i : Fin 30) (j : Fin 2), x = generator i j}

noncomputable def productPolytope : Set Space := Q ×ˢ Q

def embedSingle (z : SingleLattice) : SingleSpace :=
  (fun i => (z.1 i : ℝ), (z.2 : ℝ))

def embed (z : LatticePoint) : Space := (embedSingle z.1, embedSingle z.2)

def InDilate (k : ℕ) (z : LatticePoint) : Prop :=
  ∃ x ∈ productPolytope, (k : ℝ) • x = embed z

def HasDecomposition (k : ℕ) : Prop :=
  ∀ z : LatticePoint, InDilate k z →
    ∃ v : Fin k → LatticePoint,
      (∀ i : Fin k, embed (v i) ∈ productPolytope) ∧ (∑ i : Fin k, v i) = z

noncomputable def starCoefficient (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - k) * (Nat.choose 59 (r - k) : ℤ) *
      ({z : LatticePoint | InDilate k z}.ncard : ℤ)

/-- Theorem 1.3, the explicit very ample Cartesian square with a non-unimodal h-star vector. -/
theorem main :
    Module.finrank ℝ (affineSpan ℝ productPolytope).direction = 58 ∧
    (Set.extremePoints ℝ productPolytope).ncard = 3600 ∧
    (∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → HasDecomposition k) ∧
    (∃ k : ℕ, 2 ≤ k ∧ ¬ HasDecomposition k) ∧
    starCoefficient 26 < starCoefficient 25 ∧ starCoefficient 26 < starCoefficient 27 := by
  sorry

end OMA.S_arxiv_2608_21507
