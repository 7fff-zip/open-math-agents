import Mathlib

/-!
# Continuity of solution maps under parameter-dependent convex constraints

Source: https://mathoverflow.net/questions/357487
Credit: @yhay81

Optimization with a parameter-dependent constraint. Suggested claim: if the cost
`f p x` and the constraint function `g p x` are jointly continuous in `(p, x)`
and convex in `x` for each parameter `p`, and for every `p` the problem
`min f p x` subject to `g p x ≤ 0` has a minimizer, then the minimizers can be
chosen to depend continuously on `p`.
-/

namespace OMA.S_mo_357487

theorem main :
    ∀ (n : ℕ) (f g : ℝ → (Fin n → ℝ) → ℝ),
      Continuous (fun q : ℝ × (Fin n → ℝ) => f q.1 q.2) →
      Continuous (fun q : ℝ × (Fin n → ℝ) => g q.1 q.2) →
      (∀ p, ConvexOn ℝ Set.univ (f p)) →
      (∀ p, ConvexOn ℝ Set.univ (g p)) →
      (∀ p, ∃ x, g p x ≤ 0 ∧ ∀ y, g p y ≤ 0 → f p x ≤ f p y) →
      ∃ xs : ℝ → (Fin n → ℝ), Continuous xs ∧
        ∀ p, g p (xs p) ≤ 0 ∧ ∀ y, g p y ≤ 0 → f p (xs p) ≤ f p y := by
  sorry

end OMA.S_mo_357487
