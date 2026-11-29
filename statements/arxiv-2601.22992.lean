import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2601_22992

noncomputable def rationalHull {n : ℕ} (v : Finset (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun x : Fin n → ℚ => fun i : Fin n => (x i : ℝ)) '' (v : Set (Fin n → ℚ)))

noncomputable def latticeCount {n : ℕ} (P : Set (Fin n → ℝ)) (k : ℤ) : ℕ :=
  {z : Fin n → ℤ | ∃ x ∈ P, (k : ℝ) • x = fun i : Fin n => (z i : ℝ)}.ncard

def HasLeastPeriod (f : ℤ → ℚ) (p : ℕ) : Prop :=
  IsLeast {q : ℕ | 0 < q ∧ Function.Periodic f (q : ℤ)} p

/-- Theorem 1.3, realization of the period sequence with prescribed linear period. -/
theorem main :
    ∀ (n p : ℕ), 2 ≤ n → 0 < p →
      ∃ (v : Finset (Fin n → ℚ)) (c : Fin (n + 1) → ℤ → ℚ),
        affineSpan ℝ (rationalHull v) = ⊤ ∧
        (∀ k : ℤ, 1 ≤ k →
          (latticeCount (rationalHull v) k : ℚ) = ∑ i : Fin (n + 1), c i k * (k : ℚ) ^ i.val) ∧
        (∀ i : Fin (n + 1), HasLeastPeriod (c i) (if i.val = 1 then p else 1)) := by
  sorry

end OMA.S_arxiv_2601_22992
