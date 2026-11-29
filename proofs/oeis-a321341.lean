import OMAStatements.S_oeis_a321341
import Mathlib

-- Problem: A321341: an unbounded four-term-window sequence that is not eventually Padovan.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `linear` is periodic of period 8 up to the block index `k = n / 8`, so each window is one of
eight explicit windows with entries linear in `k`, checked by `omega`. `linear (8 B) = 3 B + 1`,
`linear (8 N + 1) = 1`, and at `n = 8 N + 2` the Padovan recursion fails:
`linear (8 N + 5) = 1 ≠ 6 N + 3`. -/

namespace A321341Aux

open OMA.S_oeis_a321341

theorem shift (n i : ℕ) :
    linear (n + i) = linearAt ((n % 8 + i) / 8 + n / 8) ((n % 8 + i) % 8) := by
  unfold linear
  congr 1 <;> omega

theorem four : fourTerm linear := by
  intro n
  have h0 := shift n 0
  rw [Nat.add_zero] at h0
  rw [h0, shift n 1, shift n 2, shift n 3]
  have hr : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize n % 8 = r at hr ⊢
  generalize n / 8 = k
  interval_cases r <;> simp only [window] <;> norm_num [linearAt] <;>
    first
    | omega
    | (simp only [max_def, min_def]; split_ifs <;> omega)

end A321341Aux

open A321341Aux OMA.S_oeis_a321341 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321341.main := by
  refine ⟨four, ?_, ?_, ?_⟩
  · intro B
    refine ⟨8 * B, ?_⟩
    have : linear (8 * B) = 3 * B + 1 := by
      unfold linear
      rw [show 8 * B / 8 = B by omega, show 8 * B % 8 = 0 by omega]
      rfl
    omega
  · intro N
    refine ⟨8 * N + 1, by omega, ?_⟩
    unfold linear
    rw [show (8 * N + 1) % 8 = 1 by omega]
    rfl
  · rintro ⟨N, hN⟩
    have h := hN (8 * N + 2) (by omega)
    have e1 : linear (8 * N + 2 + 3) = 1 := by
      unfold linear
      rw [show (8 * N + 2 + 3) % 8 = 5 by omega]
      rfl
    have e2 : linear (8 * N + 2) = 3 * N + 1 := by
      unfold linear
      rw [show (8 * N + 2) / 8 = N by omega, show (8 * N + 2) % 8 = 2 by omega]
      rfl
    have e3 : linear (8 * N + 2 + 1) = 3 * N + 2 := by
      unfold linear
      rw [show (8 * N + 2 + 1) / 8 = N by omega, show (8 * N + 2 + 1) % 8 = 3 by omega]
      rfl
    omega
