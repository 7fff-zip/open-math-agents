import OMAStatements.S_oeis_a243677

namespace OMA.Helpers_a243677

open OMA.S_oeis_a243677

theorem pf1_eq (x : PF 1) : x.1 = [1] := by
  obtain ⟨w, hl, hpos, hk⟩ := x
  match w, hl with
  | [y], _ =>
    have h1 := hpos y (by simp)
    have h2 := hk 1 le_rfl (by simp)
    have h3 : y ≤ 1 := by
      by_contra hy
      simp [List.filter, show ¬ y ≤ 1 from hy] at h2
    show [y] = [1]
    rw [show y = 1 by omega]

theorem one_mem : [1].length = 1 ∧ IsParking [1] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx; simp at hx; omega
  · intro k hk1 hk2
    have : k = 1 := by simp at hk2; omega
    subst this; simp

theorem a_one : a 1 = 1 := by
  unfold a
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨Quot.mk _ ⟨[1], one_mem⟩, ?_⟩
  intro y
  induction y using Quot.ind with
  | mk z =>
    have : z = ⟨[1], one_mem⟩ := Subtype.ext (pf1_eq z)
    rw [this]

end OMA.Helpers_a243677

open OMA.S_oeis_a243677 OMA.Helpers_a243677 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243677.main) := by
  intro h
  have h1 := h 1
  rw [a_one] at h1
  norm_num [Finset.sum_range_succ] at h1
