import FormalConjectures.ErdosProblems.«358»

/-! An odd divisor `d = 2j + 1` of `n`, with `c = n / d`, gives the interval
`[c - j + (j + 1 - c), c + j]` (truncated subtraction); every representation of `n` arises
this way from exactly one odd divisor. -/

open Finset Erdos358

theorem OMA.solution : type_of% @Erdos358.f_id := by
  funext n
  rw [f, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
    exact Set.Infinite.ncard (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 2, 1))
      (fun a b h => by simpa using h) fun k => ⟨by omega, by omega, by simp⟩)
  have S (u k : ℕ) : 2 * ∑ i ∈ Icc u (u + k), id i = (k + 1) * (2 * u + k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, ih, id]; ring
  refine (Set.ncard_congr (fun d _ => (n / d - d / 2 + (d / 2 + 1 - n / d), n / d + d / 2))
    ?_ ?_ ?_).symm
  · intro d hd
    simp at hd
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, j, rfl⟩ := hd
    simp at h0
    rw [Nat.mul_div_cancel_left _ (by omega), show (2 * j + 1) / 2 = j by omega]
    refine ⟨by omega, by omega, ?_⟩
    rcases lt_or_ge j c with h | h
    · have := S (c - j) (2 * j)
      rw [show c - j + 2 * j = c + j by omega, show 2 * (c - j) + 2 * j = 2 * c by omega] at this
      rw [show c - j + (j + 1 - c) = c - j by omega]
      linarith
    · have := S (j + 1 - c) (2 * c - 1)
      rw [show j + 1 - c + (2 * c - 1) = c + j by omega, show 2 * c - 1 + 1 = 2 * c by omega,
        show 2 * (j + 1 - c) + (2 * c - 1) = 2 * j + 1 by omega] at this
      rw [show c - j + (j + 1 - c) = j + 1 - c by omega]
      linarith
  · intro d d' hd hd' h
    simp [Nat.odd_iff] at hd hd' h
    omega
  · rintro ⟨u, v⟩ ⟨hu, -, hs⟩
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_add_of_le (show u ≤ v by by_contra h; simp [Icc_eq_empty h] at hs; omega)
    have := hs ▸ S u k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · obtain rfl : n = (2 * j + 1) * (u + j) := by linarith
      exact ⟨2 * j + 1, by simp; omega, by simp; omega⟩
    · obtain rfl : n = (2 * (u + j) + 1) * (j + 1) := by linarith
      exact ⟨2 * (u + j) + 1, by simp, by simp; omega⟩
