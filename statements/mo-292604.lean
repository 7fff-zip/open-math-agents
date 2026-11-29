import Mathlib

namespace OMA.S_mo_292604

/-- The set of real eigenvalues of a real square matrix. -/
def eigenvalueSet {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : Set ℝ :=
  {μ : ℝ | ∃ v : α → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v}

/-- The set of bilinear magnitudes `|uᵀ B v|` over unit vectors `u, v`, whose maximum is
the largest singular value `σ_max(B)`. -/
def singularValueRange {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Set ℝ :=
  {r : ℝ | ∃ u : Fin m → ℝ, ∃ v : Fin n → ℝ,
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ r = |u ⬝ᵥ (B.mulVec v)|}

/-- Sharp two-sided bounds on the maximum singular value `σ_max(B)` of the off-diagonal block `B`
in a symmetric positive definite block matrix `X = [[A, B], [Bᵀ, C]]` in terms of the minimum
and maximum eigenvalues of `A`, `C`, and `X`. -/
theorem main : ∀ {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (_hA : A.IsSymm) (_hC : C.IsSymm)
    (_hX_pos : ∀ z : Fin m ⊕ Fin n → ℝ, z ≠ 0 →
      0 < z ⬝ᵥ ((Matrix.fromBlocks A B B.transpose C).mulVec z))
    {a_min a_max c_min c_max x_min x_max σ : ℝ}
    (_ha_min : IsLeast (eigenvalueSet A) a_min)
    (_ha_max : IsGreatest (eigenvalueSet A) a_max)
    (_hc_min : IsLeast (eigenvalueSet C) c_min)
    (_hc_max : IsGreatest (eigenvalueSet C) c_max)
    (_hx_min : IsLeast (eigenvalueSet (Matrix.fromBlocks A B B.transpose C)) x_min)
    (_hx_max : IsGreatest (eigenvalueSet (Matrix.fromBlocks A B B.transpose C)) x_max)
    (_hσ : IsGreatest (singularValueRange B) σ),
    max (Real.sqrt ((a_min - x_min) * (c_min - x_min)))
        (Real.sqrt ((x_max - a_max) * (x_max - c_max))) ≤ σ ∧
    σ ≤ min (Real.sqrt ((a_max - x_min) * (c_max - x_min)))
            (Real.sqrt ((x_max - a_min) * (x_max - c_min))) := by
  sorry

end OMA.S_mo_292604
