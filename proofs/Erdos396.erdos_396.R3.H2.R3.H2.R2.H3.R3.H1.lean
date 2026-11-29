import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  have G : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    haveI := Fact.mk hp
    rw [Nat.centralBinom_eq_two_mul_choose]
    apply dvd_of_one_le_padicValNat
    rw [padicValNat_choose (b := max (Nat.log p (2 * n)) j + 1) (by omega)
      (Nat.lt_succ_of_le (le_max_left _ _)), show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le (le_max_right _ _)⟩,
      by omega⟩⟩
  intro n p j hp hj h
  apply G n p j hp hj
  by_contra hlt
  push_neg at hlt
  have hd := Nat.div_add_mod n (p ^ j)
  have hq : 2 * n / p ^ j = 2 * (n / p ^ j) := by
    apply Nat.div_eq_of_lt_le
    · have e : 2 * (n / p ^ j) * p ^ j = 2 * (p ^ j * (n / p ^ j)) := by ring
      omega
    · have e : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
      omega
  rw [hq] at h
  exact lt_irrefl _ h

