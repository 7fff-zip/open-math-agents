import OMAStatements.S_mo_275900
import Mathlib

namespace OMA.P_mo_275900

/-- The single generator `u = 1` in `R^1`. -/
def u : Fin 1 → ℝ := fun _ => 1

/-- The objective `f(x) = x_0`. -/
def f : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

/-- The constraint map `A x = -x`. -/
def A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := -LinearMap.id

/-- The right-hand side `b = -2`, so that `A x - b ∈ K` means `x ≤ 2`. -/
def b : Fin 1 → ℝ := fun _ => -2

lemma f_ne : f ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h u
  simp [f, u] at this

lemma A_ne : A ≠ 0 := by
  intro h
  have := congrFun (LinearMap.congr_fun h u) 0
  simp [A, u] at this

end OMA.P_mo_275900

open OMA.P_mo_275900 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275900.main) := by
  intro h
  have key := (h 1 1 {u} f A b (ProperCone.positive ℝ (Fin 1 → ℝ)) f_ne A_ne 2).mp
  have h1 : IsGreatest (f '' {x | x ∈ PointedCone.hull ℝ ({u} : Set (Fin 1 → ℝ)) ∧
      A x - b ∈ ProperCone.positive ℝ (Fin 1 → ℝ)}) 2 := by
    constructor
    · refine ⟨fun _ => 2, ⟨?_, ?_⟩, ?_⟩
      · have hu : u ∈ PointedCone.hull ℝ ({u} : Set (Fin 1 → ℝ)) :=
          PointedCone.subset_hull (Set.mem_singleton u)
        have h2 := Submodule.smul_mem (PointedCone.hull ℝ ({u} : Set (Fin 1 → ℝ)))
          (2 : NNReal) hu
        have e : (fun _ => (2 : ℝ)) = (2 : NNReal) • u := by
          funext i
          rw [Pi.smul_apply, NNReal.smul_def]
          simp [u]
        rw [e]
        exact h2
      · rw [ProperCone.mem_positive]
        intro i
        simp [A, b]
      · simp [f]
    · rintro y ⟨x, ⟨_, hx⟩, rfl⟩
      rw [ProperCone.mem_positive] at hx
      have := hx 0
      simp [A, b] at this
      simp only [f, LinearMap.coe_proj, Function.eval]
      linarith
  obtain ⟨⟨x, ⟨hxU, _⟩, hx2⟩, _⟩ := key h1
  rw [Set.mem_singleton_iff] at hxU
  subst hxU
  simp [f, u] at hx2
