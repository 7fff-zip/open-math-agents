import Mathlib

namespace OMA.S_mo_177286

/-- The entrywise `ℓ₁` norm of a real matrix: the sum of absolute values of its entries. -/
def entryL1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

/-- Given real matrices `X : p × r` and `Y : r × q` with `1 ≤ r < min(p, q)` and `rank(Y) < r`,
can one always find `X' : p × (r - 1)` and `Y' : (r - 1) × q` such that `X' Y' = X Y`,
`‖X'‖₁ ≤ ‖X‖₁`, and `‖Y'‖₁ ≤ ‖Y‖₁`?
No: there exist such matrices (e.g. for `p = q = 5, r = 4`) for which no such rank-reduced
factorization exists. -/
theorem main :
    ¬ (∀ (p q r : ℕ), 1 ≤ r → r < p → r < q →
        ∀ (X : Matrix (Fin p) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ),
          Y.rank < r →
          ∃ (X' : Matrix (Fin p) (Fin (r - 1)) ℝ) (Y' : Matrix (Fin (r - 1)) (Fin q) ℝ),
            X' * Y' = X * Y ∧
            entryL1Norm X' ≤ entryL1Norm X ∧
            entryL1Norm Y' ≤ entryL1Norm Y) := by
  sorry

end OMA.S_mo_177286
