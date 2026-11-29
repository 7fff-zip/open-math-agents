import OMAStatements.S_mo_405933
import Mathlib

open OMA.S_mo_405933

private theorem residue (q : ℕ) :
    2 ^ (256359 + 312500 * q) ≡ 6847488 [MOD 100000000] := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
    exact (ih.mul_right _).trans (by decide +kernel)

private theorem test (b n : ℕ) (hb : 2 ≤ b) :
    hasZero b n ↔ ∃ j : ℕ, b ^ j ≤ n ∧ n % b ^ (j + 1) < b ^ j := by
  unfold hasZero
  apply exists_congr
  intro j
  rw [pow_succ, ← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff_lt (by positivity : 0 < b ^ j)]

private theorem zero_of_residue (e : ℕ) (he : 24 ≤ e) (hr : e % 312500 = 256359) :
    hasZero 10 (2 ^ e) := by
  apply (test 10 _ (by decide)).2
  refine ⟨7, ?_, ?_⟩
  · calc
      10 ^ 7 ≤ 2 ^ 24 := by decide
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  · have hdecomp : e = 256359 + 312500 * (e / 312500) := by
      rw [← hr, Nat.mod_add_div]
    have hmod : 2 ^ e ≡ 6847488 [MOD 100000000] := by
      calc
        2 ^ e = 2 ^ (256359 + 312500 * (e / 312500)) := congrArg (2 ^ ·) hdecomp
        _ ≡ 6847488 [MOD 100000000] := residue _
    exact lt_of_eq_of_lt hmod (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_405933.main := by
  exact ⟨test, zero_of_residue _ (by decide +kernel) (by decide +kernel)⟩
