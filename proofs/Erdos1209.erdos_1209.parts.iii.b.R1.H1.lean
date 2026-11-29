import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_b_R1
import Mathlib

-- READY step Erdos1209.erdos_1209.parts.iii.b.R1.H1 | PR 78224 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1.H1 := by
  rintro ⟨m, h2, h5, h7, hp⟩
  refine ⟨2 * m + 1, fun k => ?_⟩
  have hmod : 2 ^ (2 ^ k) % 9 = 2 ∨ 2 ^ (2 ^ k) % 9 = 4 ∨ 2 ^ (2 ^ k) % 9 = 7 := by
    induction k with
    | zero => left; norm_num
    | succ j ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod]
      rcases ih with h | h | h <;> rw [h] <;> norm_num
  have hX2 : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hpp hdvd
  by_cases h5p : 5 ≤ p
  · exact hp k p hpp h5p (by rw [sq]; exact hdvd)
  · have hp2 := hpp.two_le
    generalize hX : 2 ^ (2 ^ k) = X at hmod hX2 hdvd
    interval_cases p
    · have : 2 ∣ 2 * m + 1 + X := dvd_trans ⟨2, by ring⟩ hdvd
      omega
    · have h9 : (2 * m + 1 + X) % 9 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
      omega
    · exact absurd hpp (by norm_num)
