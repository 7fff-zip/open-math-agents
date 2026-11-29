import Mathlib

namespace OMA.S_arxiv_2610_01216

abbrev ShapeMatrix (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

/-- The entrywise triple-angle formula for the inward unit-normal Gram matrix. -/
noncomputable def normalGram {n : ℕ} (K : ShapeMatrix n) : ShapeMatrix n :=
  fun i j => (3 * K i j - (K i j) ^ 3) / 2

/-- The matrix D squared minus the outer product of d divided by the number of vertices. -/
noncomputable def centeredWeight {n : ℕ} (d : Fin (n + 1) → ℝ) : ShapeMatrix n :=
  fun i j => (if i = j then (d i) ^ 2 else 0) - d i * d j / (n + 1 : ℝ)

/-- Theorem 2.3 characterizes the matrices of simplices with regular Morley simplex. -/
noncomputable def HasRegularMorley {n : ℕ} (K : ShapeMatrix n) : Prop :=
  let H := normalGram K
  (∀ i j, K i j = K j i) ∧
    (∀ i, K i i = 1) ∧
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧
    H.PosSemidef ∧ H.rank = n ∧
    (∃ S : Fin (n + 1) → ℝ, (∀ i, 0 < S i) ∧ H.mulVec S = 0) ∧
    ∃ d : Fin (n + 1) → ℝ, (∀ i, 0 < d i) ∧ H = (4 : ℝ) • (K * centeredWeight d * K)

/-- By Proposition 3.1, every transposition must change a matrix entry. -/
def NoReflection {n : ℕ} (K : ShapeMatrix n) : Prop :=
  ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ K i k ≠ K j k

/-- Conjecture 5.2 of https://arxiv.org/html/2610.01216. -/
theorem main :
    ∀ n : ℕ, 6 ≤ n → ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K := by
  sorry

end OMA.S_arxiv_2610_01216
