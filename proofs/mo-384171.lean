import OMAStatements.S_mo_384171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384171.main := by
  intro a b f _ _ hpos _ hfin
  apply (hfin.insert a |>.insert b).subset
  rintro x ⟨⟨hax, hxb⟩, hx⟩
  by_cases h₁ : x = a
  · simp [h₁]
  by_cases h₂ : x = b
  · simp [h₂]
  have hi : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hax (Ne.symm h₁), lt_of_le_of_ne hxb h₂⟩
  have hmin : IsLocalMin f x := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
    exact hx ▸ hpos y ⟨hy.1.le, hy.2.le⟩
  exact Or.inr (Or.inr ⟨hi, hmin.deriv_eq_zero⟩)
