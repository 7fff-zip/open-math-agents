import Mathlib

/-! To solve the sign equation, maximize a real quadratic form over the
finite Boolean cube. Every maximizing sign vector gives an explicit
solution by a single matrix-vector multiplication. The method applies
to every positive definite B, including the diagonal-plus-update case. -/
namespace OMA.S_mo_203146
open Matrix

def signs {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

noncomputable def candidate {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (s : Fin n → Bool) := B⁻¹ *ᵥ (p + signs s)

noncomputable def energy {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (s : Fin n → Bool) := (p + signs s) ⬝ᵥ candidate B p s

theorem main : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ), B.PosDef →
    (∃ s, ∀ t, energy B p t ≤ energy B p s) ∧
    ∀ s, (∀ t, energy B p t ≤ energy B p s) →
      B *ᵥ candidate B p s = p + fun i => Real.sign (candidate B p s i) := by sorry

end OMA.S_mo_203146
