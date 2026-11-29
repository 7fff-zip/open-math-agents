import Mathlib

/-!
MathOverflow 443716. Unimodular solutions of a system of linear equations.
https://mathoverflow.net/questions/443716
Credit: @marcusbuffett

Fix the common phase by making the first coordinate one. The minimum
of a single real polynomial of degree at most four on a compact box
decides existence. Its zero minimizers give solutions directly. With
rational or real algebraic input, this is a real-closed-field feasibility
test involving just 2(n-1) real variables for n columns.
-/
namespace OMA.S_mo_443716
open Matrix
abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def box (n : ℕ) : Set (Params n) := Set.Icc (-1) 1

def vector {n : ℕ} (p : Params n) : Fin (n+1) → ℂ := Fin.cons 1 (fun j ↦ ⟨p.1 j,p.2 j⟩)

noncomputable def cost {m n : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℂ) (p : Params n) : ℝ :=
  (∑ i, Complex.normSq ((A *ᵥ vector p) i)) +
  ∑ j : Fin n, (p.1 j ^ 2 + p.2 j ^ 2 - 1)^2

theorem main : (∀ m (A : Matrix (Fin m) (Fin 0) ℂ), ∃ z, A *ᵥ z = 0 ∧ ∀ i, ‖z i‖ = 1) ∧
    ∀ m n (A : Matrix (Fin m) (Fin (n+1)) ℂ),
      (∃ t, IsLeast (cost A '' box n) t) ∧
      ((∃ z, A *ᵥ z = 0 ∧ ∀ i, ‖z i‖ = 1) ↔ IsLeast (cost A '' box n) 0) ∧
      (∀ p ∈ box n, cost A p = 0 → A *ᵥ vector p = 0 ∧ ∀ i, ‖vector p i‖ = 1) := by sorry
end OMA.S_mo_443716
