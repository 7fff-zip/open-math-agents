import Mathlib

/-!
# Maximal totally isotropic subspaces in the split octonion algebra

Source: https://mathoverflow.net/questions/268145

Let `𝕆'` be the split octonion algebra over `ℝ`, realized as Zorn's vector-matrix algebra
of tuples `(a, u, v, b)` with `a, b ∈ ℝ` and `u, v ∈ ℝ³`, equipped with the quadratic norm
`N(a, u, v, b) = a * b - ⟨u, v⟩`.

Every maximal totally isotropic subspace `V ⊆ 𝕆'` has the form `x * 𝕆'` or `𝕆' * x` for some
nonzero zero-divisor `x ∈ 𝕆'` (`x ≠ 0`, `N(x) = 0`), where `x` is unique up to multiplication
by a nonzero real scalar, and the two families `x * 𝕆'` and `𝕆' * y` are disjoint.
-/

namespace OMA.S_mo_268145

/-- Standard dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The split octonion algebra `𝕆'` over `ℝ`, realized as Zorn's vector-matrix algebra
of tuples `(a, u, v, b)` with `a, b ∈ ℝ` and `u, v ∈ ℝ³`. -/
abbrev SplitOctonion := ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- Zorn multiplication on split octonions. -/
def octMul (x y : SplitOctonion) : SplitOctonion :=
  (x.1 * y.1 + dot3 x.2.1 y.2.2.1,
   x.1 • y.2.1 + y.2.2.2 • x.2.1 - cross3 x.2.2.1 y.2.2.1,
   y.1 • x.2.2.1 + x.2.2.2 • y.2.2.1 + cross3 x.2.1 y.2.1,
   dot3 x.2.2.1 y.2.1 + x.2.2.2 * y.2.2.2)

/-- The split-signature `(4, 4)` quadratic norm `N(a, u, v, b) = a * b - ⟨u, v⟩`. -/
def octNorm (x : SplitOctonion) : ℝ :=
  x.1 * x.2.2.2 - dot3 x.2.1 x.2.2.1

/-- The right ideal `x * 𝕆'` as a subset of `𝕆'`. -/
def leftMulSet (x : SplitOctonion) : Set SplitOctonion :=
  { z | ∃ y : SplitOctonion, z = octMul x y }

/-- The left ideal `𝕆' * x` as a subset of `𝕆'`. -/
def rightMulSet (x : SplitOctonion) : Set SplitOctonion :=
  { z | ∃ y : SplitOctonion, z = octMul y x }

/-- A subspace `V ⊆ 𝕆'` is maximal totally isotropic if `N` vanishes on `V` and no strictly
larger subspace has this property. -/
def IsMaxTotallyIsotropic (V : Submodule ℝ SplitOctonion) : Prop :=
  (∀ v ∈ V, octNorm v = 0) ∧
    ∀ W : Submodule ℝ SplitOctonion, V ≤ W → (∀ w ∈ W, octNorm w = 0) → W = V

theorem main :
    (∀ V : Submodule ℝ SplitOctonion, IsMaxTotallyIsotropic V →
      ∃ x : SplitOctonion, x ≠ 0 ∧ octNorm x = 0 ∧
        (((V : Set SplitOctonion) = leftMulSet x ∧
            ∀ y : SplitOctonion, y ≠ 0 → octNorm y = 0 →
              (V : Set SplitOctonion) = leftMulSet y → ∃ c : ℝ, c ≠ 0 ∧ y = c • x) ∨
         ((V : Set SplitOctonion) = rightMulSet x ∧
            ∀ y : SplitOctonion, y ≠ 0 → octNorm y = 0 →
              (V : Set SplitOctonion) = rightMulSet y → ∃ c : ℝ, c ≠ 0 ∧ y = c • x))) ∧
    (∀ x y : SplitOctonion, x ≠ 0 → octNorm x = 0 → y ≠ 0 → octNorm y = 0 →
      leftMulSet x ≠ rightMulSet y) := by
  sorry

end OMA.S_mo_268145
