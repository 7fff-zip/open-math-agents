import Mathlib

/-!
# Approximating smooth functions with polynomials subject to constraints

Source: https://mathoverflow.net/questions/82994

Let `h : ℝ^n → ℝ` be a smooth function with `h ∘ F = h ∘ G` for two polynomial maps
`F G : ℝ^m → ℝ^n`. The question asks whether `h` can be approximated arbitrarily well by
polynomial functions `P` that satisfy the same constraint `P ∘ F = P ∘ G`. Approximation is
taken in the topology of uniform convergence on compact sets: for every compact `K ⊆ ℝ^n` and
every `ε > 0` there should be such a polynomial `P` with `|h y - P y| < ε` for all `y ∈ K`.
-/

namespace OMA.S_mo_82994

open scoped ContDiff

theorem main :
    ∀ (m n : ℕ) (F G : Fin n → MvPolynomial (Fin m) ℝ) (h : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ h →
      (∀ x : Fin m → ℝ,
        h (fun i => MvPolynomial.eval x (F i)) = h (fun i => MvPolynomial.eval x (G i))) →
      ∀ K : Set (Fin n → ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ P : MvPolynomial (Fin n) ℝ,
          (∀ x : Fin m → ℝ,
            MvPolynomial.eval (fun i => MvPolynomial.eval x (F i)) P =
              MvPolynomial.eval (fun i => MvPolynomial.eval x (G i)) P) ∧
          ∀ y ∈ K, |h y - MvPolynomial.eval y P| < ε := by
  sorry

end OMA.S_mo_82994
