import Mathlib

namespace OMA.S_mo_285526

open MvPolynomial

/-- MathOverflow 285526, "Proving the existence of a continuous function that satisfy a certain
property from a finite version of this property"
https://mathoverflow.net/questions/285526

Let `M ⊆ [0,1] × ℝⁿ` be a compact set described by finitely many polynomial equalities
(`P`), non-strict inequalities (`Q`) and strict inequalities (`R`) in the variables
`(t, x₁, …, xₙ)` (variable `none` is `t`, variable `some i` is `xᵢ`). Let `δ₀ > 0`. Suppose that
for every finite set of times `t₁, …, t_K ∈ [0,1]` there is a continuous `x : [0,1] → ℝⁿ`
whose graph lies in `M` with `‖x(t_k)‖ ≥ δ₀` for all `k`. The question asks whether there must
then be a continuous `x : [0,1] → ℝⁿ` whose graph lies in `M` with `‖x(t)‖ ≥ δ₀` for every
`t ∈ [0,1]`. We state that claim (Euclidean norm on `ℝⁿ`). -/
theorem main : ∀ (n : ℕ) (P Q R : Finset (MvPolynomial (Option (Fin n)) ℝ)) (δ₀ : ℝ),
    let pt : ℝ × EuclideanSpace ℝ (Fin n) → Option (Fin n) → ℝ :=
      fun p i => Option.elim i p.1 p.2
    let M : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | (∀ q ∈ P, eval (pt p) q = 0) ∧ (∀ q ∈ Q, 0 ≤ eval (pt p) q) ∧
        (∀ q ∈ R, 0 < eval (pt p) q)}
    (∀ p ∈ M, p.1 ∈ Set.Icc (0 : ℝ) 1) → IsCompact M → 0 < δ₀ →
    (∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Set.Icc 0 1 →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (t, x t) ∈ M) ∧ ∀ t ∈ T, δ₀ ≤ ‖x t‖) →
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn x (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (t, x t) ∈ M) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, δ₀ ≤ ‖x t‖ := by
  sorry

end OMA.S_mo_285526
