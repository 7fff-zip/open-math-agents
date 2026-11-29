import OMAStatements.S_mo_359821
import Mathlib

/-!
Disproof. For `p = 2` and `n = 2`, the group `GL(2, 2)` has 6 elements, and an element of order
`2^2 - 1 = 3` is a matrix `A` with `A^3 = 1` and `A ≠ 1`; there are only 2 such matrices, and
`2 * 2 < 6` fails.
-/

namespace OMA.P_mo_359821

/-- The `2 × 2` matrices over the field with two elements. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

lemma card_units : Fintype.card (M2ˣ) = 6 := by
  decide

lemma card_cube : (Finset.univ.filter fun A : M2 => A ^ 3 = 1 ∧ A ≠ 1).card = 2 := by
  decide

lemma card_ord3 :
    Nat.card {g : GL (Fin 2) (ZMod 2) // orderOf g = 2 ^ 2 - 1} ≤ 2 := by
  have hc : Nat.card {A // A ∈ Finset.univ.filter fun A : M2 => A ^ 3 = 1 ∧ A ≠ 1} = 2 := by
    rw [Nat.card_eq_finsetCard, card_cube]
  refine le_of_le_of_eq ?_ hc
  apply Nat.card_le_card_of_injective
    (fun g => (⟨(g.1 : M2), by
      have h3 : g.1 ^ 3 = 1 := by
        have := pow_orderOf_eq_one g.1
        rw [g.2] at this
        simpa using this
      have h1 : g.1 ≠ 1 := by
        intro h
        have := g.2
        rw [h, orderOf_one] at this
        norm_num at this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have := congrArg Units.val h3
        simpa using this
      · intro h
        apply h1
        ext1
        simpa using h⟩ : {A // A ∈ Finset.univ.filter fun A : M2 => A ^ 3 = 1 ∧ A ≠ 1}))
  intro a b h
  apply Subtype.ext
  apply Units.ext
  simpa using congrArg Subtype.val h

end OMA.P_mo_359821

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359821.main) := by
  intro h
  have h1 := h 2 Nat.prime_two 2 (by norm_num)
  have h2 := OMA.P_mo_359821.card_ord3
  have h3 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    exact OMA.P_mo_359821.card_units
  omega
