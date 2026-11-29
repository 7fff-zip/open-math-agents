import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5.H3.R1.H3.R1
-- Credit: @futurum-dev

/-! With s = sqrt (M T): (3 B s)^2 ≤ 9 B^2 M T ≤ T^2, so 3 B s ≤ T; also 18 B ≤ 9 B^2 M ≤ T.
Hence B (s + 1) ≤ T, i.e. s + 1 ≤ T / B. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := by
  intro B M T hB hM hT
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le _
  generalize Nat.sqrt (M * T) = s at hs ⊢
  have h9 : (3 * (B * s)) * (3 * (B * s)) ≤ T * T :=
    calc (3 * (B * s)) * (3 * (B * s)) = 9 * B ^ 2 * (s * s) := by ring
      _ ≤ 9 * B ^ 2 * (M * T) := Nat.mul_le_mul_left _ hs
      _ = (9 * B ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ hT
  have h3 : 3 * (B * s) ≤ T := Nat.mul_self_le_mul_self_iff.mp h9
  have hB2 : 2 * B ≤ B ^ 2 := by nlinarith
  have hM2 : 9 * B ^ 2 ≤ 9 * B ^ 2 * M := Nat.le_mul_of_pos_right _ hM
  have h4 : (s + 1) * B ≤ T := by
    have : (s + 1) * B = B * s + B := by ring
    omega
  have h5 : s + 1 ≤ T / B := (Nat.le_div_iff_mul_le (by omega)).2 h4
  omega
