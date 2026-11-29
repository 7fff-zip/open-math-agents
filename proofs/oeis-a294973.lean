import OMAStatements.S_oeis_a294973
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Denominators of the convergents to the continued fraction for √7/2

We prove the linear recurrence `q n = 254 * q (n - 4) - q (n - 8)` for `n ≥ 8`
and the corresponding rational generating function identity in `PowerSeries ℤ`
for OEIS A294973.
-/

open OMA.S_oeis_a294973 PowerSeries

private lemma tailCoeff_eq (k : ℕ) :
    tailCoeff k = if k % 4 = 0 then 2 else if k % 4 = 2 then 10 else 3 := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h <;> simp [tailCoeff, h]

private lemma q_add_eight (m : ℕ) : (q (m + 8) : ℤ) = 254 * (q (m + 4) : ℤ) - (q m : ℤ) := by
  have h2 : q (m + 2) = tailCoeff (m + 2) * q (m + 1) + q m := rfl
  have h3 : q (m + 3) = tailCoeff (m + 3) * q (m + 2) + q (m + 1) := rfl
  have h4 : q (m + 4) = tailCoeff (m + 4) * q (m + 3) + q (m + 2) := rfl
  have h5 : q (m + 5) = tailCoeff (m + 5) * q (m + 4) + q (m + 3) := rfl
  have h6 : q (m + 6) = tailCoeff (m + 6) * q (m + 5) + q (m + 4) := rfl
  have h7 : q (m + 7) = tailCoeff (m + 7) * q (m + 6) + q (m + 5) := rfl
  have h8 : q (m + 8) = tailCoeff (m + 8) * q (m + 7) + q (m + 6) := rfl
  simp only [tailCoeff_eq] at h2 h3 h4 h5 h6 h7 h8
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with h | h | h | h <;>
    simp [Nat.add_mod, h] at h2 h3 h4 h5 h6 h7 h8 <;>
    omega

private lemma coeff_mul_X_pow_eq (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  rw [coeff_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - k, k)]
    · simp [coeff_X_pow]
    · intro p hp hne
      simp only [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ k := by
        intro hk
        apply hne
        ext <;> omega
      simp [coeff_X_pow, hp2]
    · intro hmem
      exfalso
      apply hmem
      simp only [Finset.mem_antidiagonal]
      omega
  · apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ k := by omega
    simp [coeff_X_pow, hp2]

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel] using q_add_eight m
  · set f : PowerSeries ℤ := mk (fun n => (q n : ℤ))
    have hf : ∀ k, coeff k f = (q k : ℤ) := fun k => coeff_mk k _
    have hL : f * ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4)) =
        f - C (254 : ℤ) * (f * X ^ 4) + f * X ^ 8 := by
      simp only [map_ofNat]
      ring
    have hR : ((1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) : PowerSeries ℤ) =
        1 + C (3 : ℤ) * X + C (31 : ℤ) * X ^ 2 + C (96 : ℤ) * X ^ 3 -
        C (31 : ℤ) * X ^ 4 + C (3 : ℤ) * X ^ 5 - X ^ 6 := by
      simp only [map_ofNat]
      ring
    rw [hL, hR]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow_eq,
      coeff_one, coeff_X, coeff_X_pow, hf]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | m
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · have hq := q_add_eight m
      have hm8 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 8 := by omega
      simp only [hm8]
      have h4 : 4 ≤ m + 8 := by omega
      have h8 : 8 ≤ m + 8 := by omega
      have hs4 : m + 8 - 4 = m + 4 := by omega
      have hs8 : m + 8 - 8 = m := by omega
      simp only [h4, h8, hs4, hs8, ↓reduceIte]
      have h0 : m + 8 ≠ 0 := by omega
      have h1 : m + 8 ≠ 1 := by omega
      have h2 : m + 8 ≠ 2 := by omega
      have h3 : m + 8 ≠ 3 := by omega
      have h4' : m + 8 ≠ 4 := by omega
      have h5 : m + 8 ≠ 5 := by omega
      have h6 : m + 8 ≠ 6 := by omega
      simp only [h0, h1, h2, h3, h4', h5, h6, ↓reduceIte, mul_zero, add_zero, sub_zero]
      omega
