import OMAStatements.S_oeis_a140462
import Mathlib

namespace OMA.P_oeis_a140462
open OMA.S_oeis_a140462 PowerSeries

theorem a0 (q : ℕ) : a (3 * q) = 5 / 2 * (q : ℚ) ^ 3 - 3 / 2 * (q : ℚ) ^ 2 := by
  unfold a
  rw [if_pos (by omega), show 3 * q / 3 = q by omega]

theorem a1 (q : ℕ) : a (3 * q + 1) = 5 / 2 * (q : ℚ) ^ 3 + (q : ℚ) ^ 2 - 1 / 2 * (q : ℚ) := by
  unfold a
  rw [if_neg (by omega), if_pos (by omega), show (3 * q + 1) / 3 = q by omega]

theorem a2 (q : ℕ) : a (3 * q + 2) = 5 / 2 * (q : ℚ) ^ 3 + 7 / 2 * (q : ℚ) ^ 2 + (q : ℚ) := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), show (3 * q + 2) / 3 = q by omega]

theorem rec8 (n : ℕ) : a (n + 8) - 2 * a (n + 7) + a (n + 6) - 2 * a (n + 5) + 4 * a (n + 4)
    - 2 * a (n + 3) + a (n + 2) - 2 * a (n + 1) + a n = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · rw [show 3 * q + 0 + 8 = 3 * (q + 2) + 2 by ring, show 3 * q + 0 + 7 = 3 * (q + 2) + 1 by ring,
      show 3 * q + 0 + 6 = 3 * (q + 2) by ring, show 3 * q + 0 + 5 = 3 * (q + 1) + 2 by ring,
      show 3 * q + 0 + 4 = 3 * (q + 1) + 1 by ring, show 3 * q + 0 + 3 = 3 * (q + 1) by ring,
      show 3 * q + 0 + 2 = 3 * q + 2 by ring, show 3 * q + 0 + 1 = 3 * q + 1 by ring,
      show 3 * q + 0 = 3 * q by ring]
    simp only [a0, a1, a2]; push_cast; ring
  · rw [show 3 * q + 1 + 8 = 3 * (q + 3) by ring, show 3 * q + 1 + 7 = 3 * (q + 2) + 2 by ring,
      show 3 * q + 1 + 6 = 3 * (q + 2) + 1 by ring, show 3 * q + 1 + 5 = 3 * (q + 2) by ring,
      show 3 * q + 1 + 4 = 3 * (q + 1) + 2 by ring, show 3 * q + 1 + 3 = 3 * (q + 1) + 1 by ring,
      show 3 * q + 1 + 2 = 3 * (q + 1) by ring, show 3 * q + 1 + 1 = 3 * q + 2 by ring]
    simp only [a0, a1, a2]; push_cast; ring
  · rw [show 3 * q + 2 + 8 = 3 * (q + 3) + 1 by ring, show 3 * q + 2 + 7 = 3 * (q + 3) by ring,
      show 3 * q + 2 + 6 = 3 * (q + 2) + 2 by ring, show 3 * q + 2 + 5 = 3 * (q + 2) + 1 by ring,
      show 3 * q + 2 + 4 = 3 * (q + 2) by ring, show 3 * q + 2 + 3 = 3 * (q + 1) + 2 by ring,
      show 3 * q + 2 + 2 = 3 * (q + 1) + 1 by ring, show 3 * q + 2 + 1 = 3 * (q + 1) by ring]
    simp only [a0, a1, a2]; push_cast; ring

end OMA.P_oeis_a140462

open OMA.P_oeis_a140462 OMA.S_oeis_a140462 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a140462.main := by
  have hL : (mk a * ((X - 1) ^ 4 * (X ^ 2 + X + 1) ^ 2) : PowerSeries ℚ) =
      mk a - C (2 : ℚ) * (mk a * X ^ 1) + mk a * X ^ 2 - C (2 : ℚ) * (mk a * X ^ 3)
      + C (4 : ℚ) * (mk a * X ^ 4) - C (2 : ℚ) * (mk a * X ^ 5) + mk a * X ^ 6
      - C (2 : ℚ) * (mk a * X ^ 7) + mk a * X ^ 8 := by
    simp only [map_ofNat]; ring
  have hR : (X ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 1) : PowerSeries ℚ) =
      X ^ 3 + X ^ 4 + C (2 : ℚ) * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals try (norm_num [a]; done)
  have h := rec8 n
  rw [show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = n + 8 by omega]
  simp only [show n + 8 - 1 = n + 7 by omega, show n + 8 - 2 = n + 6 by omega,
    show n + 8 - 3 = n + 5 by omega, show n + 8 - 4 = n + 4 by omega,
    show n + 8 - 5 = n + 3 by omega, show n + 8 - 6 = n + 2 by omega,
    show n + 8 - 7 = n + 1 by omega, show n + 8 - 8 = n by omega,
    if_pos (show 1 ≤ n + 8 by omega), if_pos (show 2 ≤ n + 8 by omega),
    if_pos (show 3 ≤ n + 8 by omega), if_pos (show 4 ≤ n + 8 by omega),
    if_pos (show 5 ≤ n + 8 by omega), if_pos (show 6 ≤ n + 8 by omega),
    if_pos (show 7 ≤ n + 8 by omega), if_pos (show 8 ≤ n + 8 by omega),
    if_neg (show n + 8 ≠ 3 by omega), if_neg (show n + 8 ≠ 4 by omega),
    if_neg (show n + 8 ≠ 6 by omega), coeff_C, if_neg (show n + 3 ≠ 0 by omega)]
  linarith
