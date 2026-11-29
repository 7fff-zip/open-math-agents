import Mathlib

/-!
# Question in Wainwright's paper about signed support recovery in lasso

Source: https://mathoverflow.net/questions/160673

Setting of M. Wainwright, Sharp thresholds for high-dimensional and noisy sparsity recovery
using l1-constrained quadratic programming (Lasso): observations `y = X β* + w` with design
`X ∈ ℝ^{n×p}`, the Lasso objective `(1/(2n)) ‖y - X β‖₂² + λ ‖β‖₁`, and the support `S` of `β*`.
The primal-dual witness construction picks a pair `(β̂, ẑ)` by the steps:

1. `β̂_j = 0` for `j ∉ S`;
2. `β̂` minimises the Lasso objective among vectors supported on `S`, and `ẑ_i` is a
   subgradient of `|·|` at `β̂_i` for `i ∈ S`;
3. `ẑ` satisfies the zero-subgradient equation `(1/n) Xᵀ (X β̂ - y) + λ ẑ = 0`, with strict dual
   feasibility `|ẑ_j| < 1` for `j ∉ S`;
4. sign consistency: `ẑ_i = sign(β*_i)` for `i ∈ S`.

Lemma 2(b) of the paper asserts that when these steps succeed, `β̂` recovers the signed support:
`sign(β̂_j) = sign(β*_j)` for every `j`. The asker suspects a gap: a coordinate `i ∈ S` with
`β̂_i = 0` but `ẑ_i = 1`. The question is why this cannot happen. The statement here answers that
it can: there is an instance where all four steps succeed but the signs are not recovered.
-/

namespace OMA.S_mo_160673

open Matrix

/-- The Lasso objective `(1/(2n)) ‖y - X β‖₂² + λ ‖β‖₁`. -/
noncomputable def lassoObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (β : Fin p → ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ i, (y i - (X *ᵥ β) i) ^ 2 + lam * ∑ j, |β j|

/-- `z` is a subgradient of the absolute value at `b`. -/
def SubgradAbs (b z : ℝ) : Prop :=
  (0 < b → z = 1) ∧ (b < 0 → z = -1) ∧ (b = 0 → |z| ≤ 1)

/-- The four steps of the primal-dual witness construction succeed with the pair `(βhat, zhat)`
for the data `X`, `y`, `lam` and the set `S`. -/
def PDWSucceeds {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (S : Finset (Fin p)) (βstar βhat zhat : Fin p → ℝ) : Prop :=
  (∀ j, j ∉ S → βhat j = 0) ∧
  (∀ β : Fin p → ℝ, (∀ j, j ∉ S → β j = 0) → lassoObj X y lam βhat ≤ lassoObj X y lam β) ∧
  (∀ i, i ∈ S → SubgradAbs (βhat i) (zhat i)) ∧
  (∀ j, (1 / (n : ℝ)) * (Xᵀ *ᵥ (X *ᵥ βhat - y)) j + lam * zhat j = 0) ∧
  (∀ j, j ∉ S → |zhat j| < 1) ∧
  (∀ i, i ∈ S → zhat i = Real.sign (βstar i))

/-- There is an instance (with `n > 0`, `λ > 0` and `S` the support of `β*`, `y = X β* + w`)
in which all steps of the primal-dual witness construction succeed, yet `β̂` does not have the
signs of `β*`. So Lemma 2(b) fails as stated. -/
theorem main :
    ∃ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (βstar : Fin p → ℝ) (w : Fin n → ℝ) (lam : ℝ)
      (S : Finset (Fin p)) (βhat zhat : Fin p → ℝ),
      0 < n ∧ 0 < lam ∧ (∀ j, j ∈ S ↔ βstar j ≠ 0) ∧
      PDWSucceeds X (X *ᵥ βstar + w) lam S βstar βhat zhat ∧
      ∃ j, Real.sign (βhat j) ≠ Real.sign (βstar j) := by
  sorry

end OMA.S_mo_160673
