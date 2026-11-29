import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- If p = 2 mod 3 and e is odd, 3 divides p + 1, which divides p^e + 1. Otherwise p^e = 1 mod 3: either p = 1 mod 3, or e = 2 r and p^2 = 1 mod 3; then 1 + p^e = 2 mod 3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H1 := by
  intro p e
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h2.nat_add_dvd_pow_add_pow p 1)
  · have : p ^ e % 3 = 1 := by
      rcases h with h1 | ⟨h1, r, rfl⟩
      · rw [Nat.pow_mod, h1]; simp
      · rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p, h1]; simp
    omega
