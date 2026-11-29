import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2502_10152

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Configuration := Fin 7 → Space

noncomputable def bipyramid (i : Fin 7) : Space :=
  if i = 0 then WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)
  else if i = 6 then WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ)
  else
    let θ : ℝ := 2 * Real.pi * ((i.val - 1 : ℕ) : ℝ) / 5
    WithLp.toLp 2 (![Real.cos θ, Real.sin θ, 0] : Fin 3 → ℝ)

def OnSphere (x : Configuration) : Prop :=
  Function.Injective x ∧ ∀ i : Fin 7, ‖x i‖ = 1

noncomputable def objective (x : Configuration) : ℝ :=
  ∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), dist (x i) (x j) ^ 2

def Maximizes (x : Configuration) : Prop :=
  OnSphere x ∧ ∀ y : Configuration, OnSphere y → objective y ≤ objective x

/-- Conjecture 1, the pentagonal bipyramid for the seven-point Fekete problem on S². -/
theorem main :
    Maximizes bipyramid ∧
      ∀ x : Configuration, Maximizes x →
        ∃ (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space),
          ∀ i : Fin 7, x i = T (bipyramid (σ i)) := by
  sorry

end OMA.S_arxiv_2502_10152
