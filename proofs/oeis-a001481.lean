import OMAStatements.S_oeis_a001481
import Mathlib.Tactic

-- First proof: @anmolspace (#9224). Lean statement: @eliayousf (#1206).
open OMA.S_oeis_a001481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001481.main := by
  have sq4 (x : ℕ) : x ^ 2 % 4 = x % 2 := by
    rw [Nat.pow_mod]
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with h | h | h | h <;> rw [h] <;> omega
  have mod4 (n : ℕ) (hn : SumTwoSquares n) : n % 4 = n % 2 ∨ n % 4 = 2 := by
    obtain ⟨x, y, rfl⟩ := hn
    have hx := sq4 x
    have hy := sq4 y
    omega
  have half (x y : ℕ) (h : (x ^ 2 + y ^ 2) % 2 = 0) :
      SumTwoSquares ((x ^ 2 + y ^ 2) / 2) := by
    -- Swapping the two squares gives a nonnegative half-difference.
    wlog hxy : y ≤ x generalizing x y
    · rw [add_comm]
      exact this y x (by simpa only [add_comm] using h) (by omega)
    have hm := sq4 x
    have hn := sq4 y
    obtain ⟨d, rfl⟩ : ∃ d, x = y + 2 * d := ⟨(x - y) / 2, by omega⟩
    refine ⟨y + d, d, ?_⟩
    rw [show (y + 2 * d) ^ 2 + y ^ 2 = 2 * ((y + d) ^ 2 + d ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have half' (a : ℕ) (ha : SumTwoSquares a) (he : a % 2 = 0) : SumTwoSquares (a / 2) := by
    obtain ⟨x, y, rfl⟩ := ha
    exact half x y he
  intro a b k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction j generalizing a b with
  | zero => norm_num; omega
  | succ j ih =>
    intro hab ha hb h
    have h4 : 4 ∣ 2 ^ (j + 1 + 1) := ⟨2 ^ j, by ring⟩
    have h2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    have ha4 := mod4 a ha
    have hb4 := mod4 b hb
    have hd := ih (a / 2) (b / 2) (by omega) (half' a ha (by omega)) (half' b hb (by omega)) (by omega)
    omega
