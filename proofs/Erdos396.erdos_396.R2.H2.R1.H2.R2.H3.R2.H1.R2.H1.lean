import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2
-- Credit: @futurum-dev

/-! Take B = 2 K L (k + 1) + B₀ + k + 2 and D = 2 K. With q = X / B we have
q (2 K L (k + 1)) ≤ q B ≤ X ≤ K C, so X + D (L ((k + 1) q)) ≤ K C + K C = D C. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2.H1 := by
  intro K k L B₀ hK hL
  refine ⟨2 * K * L * (k + 1) + B₀ + k + 2, 2 * K, by omega, by omega, by omega, by omega, ?_⟩
  intro X C hX
  have h1 : X / (2 * K * L * (k + 1) + B₀ + k + 2) * (2 * K * L * (k + 1) + B₀ + k + 2) ≤ X :=
    Nat.div_mul_le_self _ _
  generalize X / (2 * K * L * (k + 1) + B₀ + k + 2) = q at h1 ⊢
  have h2 : q * (2 * K * L * (k + 1)) ≤ X :=
    le_trans (Nat.mul_le_mul_left q (by omega)) h1
  have h3 : 2 * K * (L * ((k + 1) * q)) = q * (2 * K * L * (k + 1)) := by ring
  rw [h3]
  calc X + q * (2 * K * L * (k + 1)) ≤ K * C + K * C := Nat.add_le_add hX (h2.trans hX)
    _ = 2 * K * C := by ring
