import Mathlib

/-!
# When is this matrix singular? (question 1)

Source: https://mathoverflow.net/questions/158433
Status: open question (MathOverflow, Hans, 2014-02-23)

The question considers the matrix `A` with entries `A_{j,k} = sin(ω_j t_k + φ_j)` for
`j, k ∈ {1, …, n}`, with real `ω_j, t_k, φ_j`. Question 1 takes `t_k = k` and asks, besides the
trivial singular case `ω_j ∈ πℤ`, *whether it is true that, when `ω_j ± ω_k ∉ πℤ` for all `j, k`,
`A` is nonsingular*.

Conventions:
* Indices are `Fin n`; the column `k : Fin n` has `t_k = k + 1`, so `t` runs over `1, …, n`.
* Hypotheses: `ω_j ∉ πℤ` for every `j` (excluding the trivial case), and `ω_j + ω_k ∉ πℤ`,
  `ω_j - ω_k ∉ πℤ` for all `j ≠ k` (for `j = k` the difference is `0 ∈ πℤ`, so the condition is
  read for distinct indices).
* The phases `φ_j` are arbitrary reals, as in the question.
* `main` states the affirmative answer to question 1: `A` is nonsingular.
-/

namespace OMA.S_mo_158433

/-- The matrix `A_{j,k} = sin(ω_j (k + 1) + φ_j)`, i.e. `t_k = k` for 1-based `k`. -/
noncomputable def A {n : ℕ} (ω φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => Real.sin (ω j * ((k : ℕ) + 1 : ℝ) + φ j)

theorem main : ∀ (n : ℕ) (ω φ : Fin n → ℝ),
    (∀ j, ∀ q : ℤ, ω j ≠ q * Real.pi) →
    (∀ j k, j ≠ k → ∀ q : ℤ, ω j + ω k ≠ q * Real.pi ∧ ω j - ω k ≠ q * Real.pi) →
    (A ω φ).det ≠ 0 := by
  sorry

end OMA.S_mo_158433
