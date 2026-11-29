import OMAStatements.S_mo_471961
import Mathlib

open scoped Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471961.main) := by
  intro h
  have hcard : (Finset.univ : Finset (Fin 1 → ZMod 2)).card = 2 := by
    simp
  have hd := h 2 1 1 4 Finset.univ Nat.prime_two le_rfl le_rfl (by norm_num)
    Finset.univ_nonempty ?_ 3 ?_
  · omega
  · rw [hcard]
    have := Finset.card_le_univ (OMA.S_mo_471961.kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1 -
      OMA.S_mo_471961.kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    have h2 : ((OMA.S_mo_471961.kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1 -
      OMA.S_mo_471961.kSum (Finset.univ : Finset (Fin 1 → ZMod 2)) 1).card : ℝ) ≤ 2 := by
      exact_mod_cast this
    push_cast
    linarith
  · rw [hcard]
    refine ⟨by norm_num, ?_⟩
    intro m hm
    have hm' : ((4 : ℝ) * (2 : ℕ)) ≤ ((2 : ℕ) : ℝ) ^ m := hm
    by_contra hlt
    have hlt' : m < 3 := Nat.lt_of_not_le hlt
    interval_cases m <;> norm_num at hm'
