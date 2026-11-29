import OMAReductions.R_Erdos311_delta_ge_exp_R1

/-! Multiplication by the least common multiple clears every denominator. -/

-- Step Erdos311.delta_ge_exp.R1.H2: hypothesis H2 of reduction Erdos311.delta_ge_exp.R1
-- Credit: @ihateSAS
-- H2 := ∀ N : ℕ, 1 / ((Nat.lcmUpto N : ℝ)) ≤ Erdos311.delta N

open Finset

theorem OMA.solution : OMA.R_Erdos311_delta_ge_exp_R1.H2 := by
  intro N
  set L := Nat.lcmUpto N
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.lcmUpto_pos N
  unfold Erdos311.delta
  refine le_csInf ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩ ?_
  rintro x ⟨hx, A, hA, rfl⟩
  let k : ℤ := L - ((∑ n ∈ A, L / n : ℕ) : ℤ)
  have hk : (k : ℝ) = L * (1 - ∑ n ∈ A, (1 : ℝ) / n) := by
    simp [k, mul_sub, mul_sum]
    exact sum_congr rfl fun n hn => Nat.cast_div_charZero (by
      simpa [L, Nat.lcmUpto] using dvd_lcm (f := id) (hA hn))
  rw [div_le_iff₀ hL, mul_comm, ← abs_of_pos hL, ← abs_mul, ← hk, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (fun e => hx (abs_eq_zero.2 (by simpa [e, hL.ne'] using hk.symm)))
