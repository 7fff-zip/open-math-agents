import Mathlib

/-!
# 2-circulant d X 2d equiangular tight frames exist for every d

Source: https://arxiv.org/abs/2410.17379
Credit: Sudharsan Rajendiran

Iverson, Jasper and Mixon (More on the optimal arrangement of 2d lines in C^d, 2024) conjecture
(Conjecture 20, the medium d X 2d conjecture) that for every `d` there exists a 2-circulant `d X 2d`
equiangular tight frame (ETF). This implies their Conjecture 1 (the weak d X 2d conjecture: a
`d X 2d` ETF exists for every `d`). We state Conjecture 20 for every `d ≥ 1`.

Conventions: a `d X n` ETF is a complex matrix `Φ` with unit-norm columns, whose Gram matrix `Φ* Φ`
has off-diagonal entries of constant modulus, and whose frame operator `Φ Φ*` is a scalar multiple of
the identity. A `d X 2d` matrix is 2-circulant if it has the block form `[C₁ C₂]` with `C₁, C₂` circulant
`d X d` matrices; we index its columns by `Fin 2 × Fin d` (block, column within block) and take
`C_b = Matrix.circulant (v b)` for vectors `v b : Fin d → ℂ`.
-/

namespace OMA.S_arxiv_2410_17379

/-- `Φ` is an equiangular tight frame: unit-norm columns, Gram matrix with off-diagonal entries of
constant modulus, and frame operator a multiple of the identity. -/
def IsETF {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : Matrix (Fin d) ι ℂ) : Prop :=
  (∀ k : ι, ∑ i, ‖Φ i k‖ ^ 2 = 1) ∧
    (∃ c : ℝ, ∀ k l : ι, k ≠ l → ‖∑ i, star (Φ i k) * Φ i l‖ = c) ∧
    (∃ a : ℂ, Φ * Φ.conjTranspose = a • (1 : Matrix (Fin d) (Fin d) ℂ))

/-- The 2-circulant `d X 2d` matrix `[circulant (v 0), circulant (v 1)]`. -/
def twoCirc {d : ℕ} (v : Fin 2 → Fin d → ℂ) : Matrix (Fin d) (Fin 2 × Fin d) ℂ :=
  Matrix.of fun i k => Matrix.circulant (v k.1) i k.2

/-- Conjecture 20 of Iverson, Jasper and Mixon: a 2-circulant `d X 2d` ETF exists for every `d`. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∃ v : Fin 2 → Fin d → ℂ, IsETF (twoCirc v) := by
  sorry

end OMA.S_arxiv_2410_17379
