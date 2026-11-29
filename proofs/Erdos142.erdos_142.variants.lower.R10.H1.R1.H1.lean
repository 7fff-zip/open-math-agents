import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R10.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R10.H1.R1
-- Credit: @futurum-dev

/-! Bertrand's postulate (Mathlib: Nat.exists_prime_lt_and_le_two_mul) applied to 2N. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H1 := by
  intro N hN
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, h1, by omega⟩
