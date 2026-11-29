import Mathlib

/-!
# Matrices with small entries and prescribed prime determinant

Source: https://mathoverflow.net/questions/261481
Credit: @petepp2

Let `p` be a large prime. For which minimal `k` does a `k × k` integer matrix with entries bounded
by `100` in absolute value and determinant `p` always exist? Counting (Hadamard's bound) shows that
one cannot hope for anything better than `k = O(log p / log log p)`, while `k = O(log p)` is known
to be achievable.

We state that the optimal order `O(log p / log log p)` is achieved (for primes `p ≥ 3`, so that
`log log p > 0`).
-/

namespace OMA.S_mo_261481

/-- MathOverflow 261481: there is `C > 0` such that every prime `p ≥ 3` is the determinant of a
`k × k` integer matrix with entries in `[-100, 100]` for some `k ≤ C log p / log log p`. -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    ∃ k : ℕ, (k : ℝ) ≤ C * Real.log p / Real.log (Real.log p) ∧
      ∃ M : Matrix (Fin k) (Fin k) ℤ, (∀ i j, |M i j| ≤ 100) ∧ M.det = p := by
  sorry

end OMA.S_mo_261481
