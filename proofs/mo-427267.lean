import OMAStatements.S_mo_427267
import Mathlib

open Finset OMA.S_mo_427267

theorem OMA.solution : type_of% @OMA.S_mo_427267.main := by
  intro m n k _
  let B := board m n
  let T := bars m n k
  let r := m * n / k
  have cov (U : Finset (ℕ × ℕ)) :
      (∑ D ∈ B.powerset, if Disjoint D U then (-1 : ℤ) ^ D.card else 0) = if B ⊆ U then 1 else 0 := by
    rw [← sum_filter, show B.powerset.filter (Disjoint · U) = (B \ U).powerset by ext; simp [subset_sdiff],
      sum_powerset_neg_one_pow_card]; simp
  have av (D : Finset (ℕ × ℕ)) :
      (∑ C ∈ T.powersetCard r, if Disjoint D (C.biUnion id) then (-1 : ℤ) ^ D.card else 0) =
        (-1 : ℤ) ^ D.card * ((T.filter (Disjoint D ·)).card.choose r : ℤ) := by
    rw [← sum_filter, show (T.powersetCard r).filter (fun C => Disjoint D (C.biUnion id)) =
        (T.filter (Disjoint D ·)).powersetCard r by
      ext C; simp only [mem_filter, mem_powersetCard, disjoint_biUnion_right, id_eq, subset_iff]; aesop]
    simp [mul_comm]
  calc (((T.powersetCard r).filter (fun C => B ⊆ C.biUnion id)).card : ℤ)
      = ∑ C ∈ T.powersetCard r, if B ⊆ C.biUnion id then 1 else 0 := by rw [← sum_filter]; simp
    _ = ∑ C ∈ T.powersetCard r, ∑ D ∈ B.powerset, if Disjoint D (C.biUnion id) then (-1 : ℤ) ^ D.card else 0 := by
          simp_rw [cov]
    _ = _ := by rw [sum_comm]; simp_rw [av]; rfl
