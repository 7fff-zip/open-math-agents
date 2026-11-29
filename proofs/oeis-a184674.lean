import OMAStatements.S_oeis_a184674

open OMA.S_oeis_a184674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main := by
  intro n hn
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  let error : ℚ := 1 / (4 * (n : ℚ) ^ 2)
  have hp : 0 < error := by dsimp [error]; positivity
  have hb : error < 1 / 4 := by
    dsimp [error]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((n : ℚ) - 2)]
  have square : ((n : ℚ) / 2 - 1 / (2 * n)) ^ 2 = (n : ℚ) ^ 2 / 4 - 1 / 2 + error := by
    dsimp [error]
    field_simp
    ring
  have shift : (((n - 1 : ℕ) : ℚ) ^ 2 + 6 * ((n - 1 : ℕ) : ℚ) + 1) / 4 =
      (n : ℚ) ^ 2 / 4 - 1 + (n : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  -- The fractional part of n² / 4 is either zero or one quarter.
  have residue : n ^ 2 % 4 ≤ 1 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
  let z : ℕ := n ^ 2 / 4
  let r : ℚ := ((n ^ 2 % 4 : ℕ) : ℚ) / 4
  have base : (n : ℚ) ^ 2 / 4 = (z : ℚ) + r := by
    have : ((n ^ 2 % 4 : ℕ) : ℚ) + 4 * (z : ℚ) = (n : ℚ) ^ 2 := by exact_mod_cast Nat.mod_add_div (n ^ 2) 4
    dsimp [r]
    linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1 / 4 := div_le_div_of_nonneg_right (by exact_mod_cast residue) (by norm_num)
  rw [a, b, square, shift, Int.floor_add_intCast, base, add_comm (n : ℤ)]
  congr 1
  have lower : ⌊(z : ℚ) + r - 1 / 2 + error⌋ = (z : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [lower, eq_comm, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
