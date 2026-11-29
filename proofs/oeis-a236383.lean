import OMAStatements.S_oeis_a236383
import Mathlib

/-
Explicit witness.  With c such that 121 * c + 22 * n = 10 ^ (2 * n + 11) + 1:
  d = 2 * n + 10, k = 110 * c + 21 * n, x = 100 * c + 20 * n, y = x + n ^ 2.
Then x * (10 ^ (d + 1) + 1) + n ^ 2 = (100 c + 20 n) (121 c + 22 n) + n ^ 2 = (110 c + 21 n) ^ 2.
-/

namespace A236383P3

theorem key (n : ℕ) :
    ∃ c : ℕ, 121 * c + 22 * n = 10 ^ (2 * n + 11) + 1 ∧ n ^ 2 + 1 ≤ c := by
  induction n with
  | zero => exact ⟨826446281, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc, hn⟩ := ih
    have h1 : 1 ≤ c := le_trans (Nat.le_add_left 1 (n ^ 2)) hn
    refine ⟨100 * c + 18 * n - 1, ?_, ?_⟩
    · have hp : (10 : ℕ) ^ (2 * (n + 1) + 11) = 100 * 10 ^ (2 * n + 11) := by
        rw [show 2 * (n + 1) + 11 = (2 * n + 11) + 2 by ring, pow_add]
        ring
      rw [hp]
      clear hn
      generalize (10 : ℕ) ^ (2 * n + 11) = P at hc ⊢
      omega
    · have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      rw [h2]
      clear hc
      generalize n ^ 2 = q at hn ⊢
      omega

end A236383P3

theorem OMA.solution : type_of% @OMA.S_oeis_a236383.main := by
  intro n _
  obtain ⟨c, hc, hn⟩ := A236383P3.key n
  have h1 : 1 ≤ c := le_trans (Nat.le_add_left 1 (n ^ 2)) hn
  have e : 2 * n + 11 = 2 * n + 10 + 1 := by omega
  rw [e, pow_succ (10 : ℕ) (2 * n + 10)] at hc
  generalize hP : (10 : ℕ) ^ (2 * n + 10) = P at hc
  refine ⟨2 * n + 10, 110 * c + 21 * n, 100 * c + 20 * n, 100 * c + 20 * n + n ^ 2,
    ?_, ?_, ?_, rfl, ?_⟩
  · rw [hP]
    omega
  · exact Nat.le_add_right _ _
  · rw [pow_succ (10 : ℕ) (2 * n + 10), hP]
    generalize n ^ 2 = q at hn ⊢
    omega
  · rw [pow_succ (10 : ℕ) (2 * n + 10), hP]
    have h3 : (100 * c + 20 * n) * (P * 10) + (100 * c + 20 * n + n ^ 2)
        = (100 * c + 20 * n) * (P * 10 + 1) + n ^ 2 := by ring
    rw [h3, ← hc]
    ring

-- Re-sent after the statement was merged on main.
