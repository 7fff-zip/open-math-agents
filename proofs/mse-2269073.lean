import OMAStatements.S_mse_2269073
import Mathlib

/-! Counterexample: the consecutive primes `3415781 < 3624431` that are `341 mod 1605`. Their gap is
`208650`, but `φ(1605) log(3624431)^2 < 848 * 15.5^2 < 208650`, since `3624431 < 2^22`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2269073.main) := fun h => by
  have key := h 1605 341 3415781 3624431 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x h1 h2 h3 => by
      obtain ⟨k, rfl⟩ : ∃ k, x = 1605 * k + 341 := ⟨x / 1605, by omega⟩
      have : 2129 ≤ k := by omega
      have : k ≤ 2257 := by omega
      interval_cases k <;> norm_num
  rw [(by decide +kernel : Nat.totient 1605 = 848)] at key
  have := Real.log_lt_log (by norm_num) (by norm_num : (3624431 : ℝ) < 2 ^ 22)
  rw [Real.log_pow] at this
  have : Real.log 3624431 < 31 / 2 := by push_cast at this; linarith [Real.log_two_lt_d9]
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3624431)
  norm_num at key
  nlinarith
