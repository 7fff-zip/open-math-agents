import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R2.H1 (a large base-p digit forces a carry).
-- Take j = r + 1. Mathlib's Nat.mod_pow_succ splits n % p^(r+1) as
-- n % p^r + p^r * (n / p^r % p), so 2 * (n % p^(r+1)) >= p^r * (2 * d) >= p^r * p = p^(r+1),
-- where d = n / p^r % p is the digit with p <= 2 * d.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro p n _ ⟨r, hr⟩
  refine ⟨r + 1, Nat.succ_le_succ (Nat.zero_le r), ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
