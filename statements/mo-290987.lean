import Mathlib

/-!
Source: https://mathoverflow.net/questions/290987.
For either of the question's alphabets (with or without zero), and in fact any
finite nonempty real alphabet of size q, rank r gives at most q^r distinct
rows or columns. At rank budget 2s+1, a symmetric matrix attains at least q^s
of each. Its indices consist of the length-s words and s coordinate probes.
-/

namespace OMA.S_mo_290987

theorem main : ∀ Q : Finset ℝ, Q.Nonempty →
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j ∈ Q) →
      (Set.range A.row).ncard ≤ Q.card ^ A.rank ∧
      (Set.range A.col).ncard ≤ Q.card ^ A.rank) ∧
    (∀ s : ℕ, ∃ A : Matrix ((Fin s → Q) ⊕ Fin s) ((Fin s → Q) ⊕ Fin s) ℝ,
      A.IsSymm ∧ (∀ i j, A i j ∈ Q) ∧ A.rank ≤ 2*s+1 ∧
      Q.card^s ≤ (Set.range A.row).ncard ∧ Q.card^s ≤ (Set.range A.col).ncard) := by sorry

end OMA.S_mo_290987
