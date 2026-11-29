import OMAStatements.S_wp_cap_set

/-! `capSetSizes` ranges over all subsets, so for `n = 1` its supremum is attained only by the
whole space `{0, 1, 2}`, which is not a cap set since `0 + 1 + 2 = 0`. -/

open Finset OMA.S_wp_cap_set

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_cap_set.main) := by
  intro h
  obtain ⟨S, hS, hmax⟩ := (h 1).1
  rw [eq_of_subset_of_card_le (subset_univ S)
    (by rw [hmax]; exact le_csSup (Finset.bddAbove _) (mem_image.2 ⟨univ, mem_univ _, rfl⟩))] at hS
  rcases hS (fun _ => 0) (mem_univ _) (fun _ => 1) (mem_univ _) (fun _ => 2) (mem_univ _) (by decide)
    with h | h | h <;> exact absurd h (by decide)
