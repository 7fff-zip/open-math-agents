import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R2.H2.R2
-- Credit: @futurum-dev

/-! Every r in J is a carry position in the counted range: with r = s + 1, the residue n % p^(s+1)
equals n % p^s + p^s * (digit s), and the digit d satisfies p <= 2 d, so p^(s+1) <= 2 (n % p^(s+1)) <= 2 n,
which also gives r <= log_p (2 n). Hence J is a subset of the filtered interval. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2.H2 := by
  intro p n e J hp hJ
  apply Finset.card_le_card
  intro r hr
  obtain ⟨her, hdig⟩ := hJ r hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hdig
  have hmod : n % p ^ (s + 1) = n % p ^ s + p ^ s * (n / p ^ s % p) := Nat.mod_pow_succ
  have hcarry : p ^ (s + 1) ≤ 2 * (n % p ^ (s + 1)) := by
    rw [hmod, pow_succ]
    have h1 : p ^ s * p ≤ p ^ s * (2 * (n / p ^ s % p)) := Nat.mul_le_mul_left _ hdig
    nlinarith [Nat.zero_le (n % p ^ s)]
  have hle : p ^ (s + 1) ≤ 2 * n := le_trans hcarry (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  have hn : 2 * n ≠ 0 := by
    have : 0 < p ^ (s + 1) := pow_pos hp.pos _
    omega
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨her, Nat.le_log_of_pow_le hp.one_lt hle⟩, hcarry⟩
