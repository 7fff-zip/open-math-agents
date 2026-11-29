import OMAStatements.S_mo_184855

-- Counterexample with n = 1: A = (-1, 1) \ {0}. Its boundary is {-1, 0, 1}, but the boundary
-- of its closure [-1, 1] is {-1, 1}.

namespace OMA.P184855

open MeasureTheory

def B : Set ℝ := Set.Ioo (-1) 0 ∪ Set.Ioo 0 1

theorem zero_mem_frontier : (0 : ℝ) ∈ frontier B := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨?_, ?_⟩
  · rw [B, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    left; simp
  · intro h
    have := interior_subset h
    simp [B] at this

theorem zero_not_mem_frontier_closure : (0 : ℝ) ∉ frontier (closure B) := by
  have hc : Set.Ioo (-1 : ℝ) 1 ⊆ closure B := by
    rw [B, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    intro x hx
    rcases le_total x 0 with h | h
    · left; exact ⟨hx.1.le, h⟩
    · right; exact ⟨h, hx.2.le⟩
  intro h
  have hi : (0 : ℝ) ∈ interior (closure B) :=
    interior_mono hc (by rw [isOpen_Ioo.interior_eq]; norm_num)
  exact h.2 hi

theorem frontier_sub : frontier B ⊆ {-1, 0, 1} := by
  intro x hx
  have hcl : x ∈ closure B := hx.1
  have hni : x ∉ interior B := hx.2
  have hBo : IsOpen B := isOpen_Ioo.union isOpen_Ioo
  rw [hBo.interior_eq] at hni
  rw [B, closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)] at hcl
  simp only [B, Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hni
  simp only [Set.mem_union, Set.mem_Icc] at hcl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨h1, h2⟩ := hni
  rcases hcl with ⟨a, b⟩ | ⟨a, b⟩
  · rcases h1 with h | h
    · left; linarith
    · right; left; linarith
  · rcases h2 with h | h
    · right; left; linarith
    · right; right; linarith

theorem main_false : ¬ (∀ (n : ℕ) (A : Set (Fin n → ℝ)), Bornology.IsBounded A →
    volume (frontier A) = 0 → frontier A = frontier (closure A)) := by
  intro h
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hfr : frontier (e ⁻¹' B) = e ⁻¹' frontier B := (e.preimage_frontier B).symm
  have hcl : closure (e ⁻¹' B) = e ⁻¹' closure B := (e.preimage_closure B).symm
  have hbd : Bornology.IsBounded (e ⁻¹' B) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have : x 0 ∈ B := hx
    rw [Real.norm_eq_abs, abs_le]
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  have hvol : volume (frontier (e ⁻¹' B)) = 0 := by
    rw [hfr]
    have hfin : (e ⁻¹' frontier B).Finite := by
      have : e ⁻¹' frontier B = e.symm '' frontier B := by rw [e.image_symm]
      rw [this]
      exact ((Set.toFinite ({-1, 0, 1} : Set ℝ)).subset frontier_sub).image _
    exact hfin.measure_zero _
  have key := h 1 (e ⁻¹' B) hbd hvol
  rw [hcl, hfr, ← e.preimage_frontier] at key
  have key2 : frontier B = frontier (closure B) :=
    (Set.preimage_injective.mpr e.surjective) key
  exact zero_not_mem_frontier_closure (key2 ▸ zero_mem_frontier)

end OMA.P184855

open OMA.P184855 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184855.main) := main_false
