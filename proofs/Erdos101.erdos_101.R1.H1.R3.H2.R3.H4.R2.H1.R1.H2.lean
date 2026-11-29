import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1
-- Credit: @futurum-dev

/-! Purely combinatorial (the lines are labels). For a label L with fibre size s(L) in {1, 2, 3} let t(L)
be the size of the fibre inside W' (equal to s(L) if s(L) <= 2). Then 6 <= 4 t(L) + 2 s(L) for every L, so
6 |P| <= 4 |W'| + 2 |W|, and with |W| <= 2 |P| this gives |W| <= 4 |W'|. A fibre of W' lies inside a fibre
of W of size at most 2. -/

namespace OMA101Fib

lemma gen {α β : Type*} [DecidableEq α] [DecidableEq β] (W : Finset α) (ℓ : α → β)
    (h3 : ∀ L ∈ W.image ℓ, (W.filter (fun p => ℓ p = L)).card ≤ 3)
    (hav : W.card ≤ 2 * (W.image ℓ).card) :
    W.card ≤ 4 * (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).card ∧
      ∀ L ∈ (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).image ℓ,
        ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card ≤ 2 := by
  have hW : W.card = ∑ L ∈ W.image ℓ, (W.filter (fun p => ℓ p = L)).card :=
    Finset.card_eq_sum_card_image ℓ W
  have hW' : (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).card
      = ∑ L ∈ W.image ℓ, ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun p hp => Finset.mem_image_of_mem ℓ (Finset.filter_subset _ _ hp))
  have hterm : ∀ L ∈ W.image ℓ, 6 ≤
      4 * ((W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun p => ℓ p = L)).card + 2 * (W.filter (fun p => ℓ p = L)).card := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hL
    have hpos : 0 < (W.filter (fun r => ℓ r = ℓ p)).card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
    by_cases h : (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2
    · have he : (W.filter (fun p => (W.filter (fun r => ℓ r = ℓ p)).card ≤ 2)).filter
          (fun r => ℓ r = ℓ p) = W.filter (fun r => ℓ r = ℓ p) := by
        ext r
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hr, -⟩, e⟩
          exact ⟨hr, e⟩
        · rintro ⟨hr, e⟩
          exact ⟨⟨hr, by rw [e]; exact h⟩, e⟩
      rw [he]
      omega
    · omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hW, ← hW'] at hsum
  refine ⟨by omega, ?_⟩
  intro L hL
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hL
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
    (Finset.mem_filter.1 hp).2

end OMA101Fib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H2 := by
  intro W q
  intro P h3 hav W'
  have key := OMA101Fib.gen W (fun p => line[ℝ, q, p]) h3 hav
  exact key
