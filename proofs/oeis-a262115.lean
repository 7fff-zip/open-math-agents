import OMAStatements.S_oeis_a262115
import Mathlib

/-!
# A262115: proof of Barker's recurrence (after Robert Israel)

Credit: @ivillar

Write the base as b = 7K + d. The row length depends only on d (1, 1, 3, 6, 3, 6, 2 for
d = 0, ..., 6), so seven consecutive rows fill a block of 22 digits. Long division gives
the next digit from the previous remainder r = d^k mod 7. It is r*K + floor(r*d/7),
which is affine in K. At a fixed offset in each block of 22, the second difference is zero.
-/

namespace PA262115
open OMA.S_oeis_a262115

-- In long division, only the previous remainder contributes the next digit.
private theorem digit_from_remainder (b k : ℕ) (hb : 0 < b) :
    digit b (k + 1) = (b ^ k % 7) * b / 7 := by
  have hsplit : b ^ k * b = (b ^ k % 7) * b + (b * (b ^ k / 7)) * 7 := by
    calc
      _ = (b ^ k % 7 + 7 * (b ^ k / 7)) * b := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hlt : (b ^ k % 7) * b / 7 < b :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by
      simpa only [Nat.mul_comm 7 b] using
        Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (b ^ k) (by decide : 0 < 7)) hb)
  rw [digit, pow_succ, hsplit, Nat.add_mul_div_right _ _ (by decide),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem digit_affine (K d : ℕ) (hb : 0 < 7 * K + d) (k : ℕ) :
    digit (7 * K + d) (k + 1) = (d ^ k % 7) * K + (d ^ k % 7) * d / 7 := by
  have hmod : (7 * K + d) % 7 = d % 7 := by omega
  have hpow : (7 * K + d) ^ k % 7 = d ^ k % 7 := by
    rw [Nat.pow_mod (7 * K + d), hmod, ← Nat.pow_mod]
  rw [digit_from_remainder _ _ hb, hpow,
    show (d ^ k % 7) * (7 * K + d) = (d ^ k % 7) * d + ((d ^ k % 7) * K) * 7 by ring,
    Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]

theorem ord2 : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m
  all_goals decide

theorem ord3 : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m
  all_goals decide

theorem ord4 : orderOf (4 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m
  all_goals decide

theorem ord5 : orderOf (5 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m
  all_goals decide

theorem ord6 : orderOf (6 : ZMod 7) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m
  all_goals decide


theorem len0 (b : ℕ) (h : b % 7 = 0) : len b = 1 := by
  unfold len; rw [if_pos h]

theorem len1 (b : ℕ) (h : b % 7 = 1) : len b = 1 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h, Nat.cast_one, orderOf_one]

theorem len2 (b : ℕ) (h : b % 7 = 2) : len b = 3 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h]
  exact ord2

theorem len3 (b : ℕ) (h : b % 7 = 3) : len b = 6 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h]
  exact ord3

theorem len4 (b : ℕ) (h : b % 7 = 4) : len b = 3 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h]
  exact ord4

theorem len5 (b : ℕ) (h : b % 7 = 5) : len b = 6 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h]
  exact ord5

theorem len6 (b : ℕ) (h : b % 7 = 6) : len b = 2 := by
  unfold len
  rw [if_neg (by omega), ← ZMod.natCast_mod, h]
  exact ord6


theorem row_2 (Q : ℕ) : row (7 * Q + 2) = [1 * Q + 0, 2 * Q + 0, 4 * Q + 1] := by
  unfold row
  rw [len2 _ (by omega)]
  norm_num [List.range_succ, digit_affine Q 2 (by omega)]

theorem row_3 (Q : ℕ) : row (7 * Q + 3) = [1 * Q + 0, 3 * Q + 1, 2 * Q + 0, 6 * Q + 2, 4 * Q + 1, 5 * Q + 2] := by
  unfold row
  rw [len3 _ (by omega)]
  norm_num [List.range_succ, digit_affine Q 3 (by omega)]

theorem row_4 (Q : ℕ) : row (7 * Q + 4) = [1 * Q + 0, 4 * Q + 2, 2 * Q + 1] := by
  unfold row
  rw [len4 _ (by omega)]
  norm_num [List.range_succ, digit_affine Q 4 (by omega)]

theorem row_5 (Q : ℕ) : row (7 * Q + 5) = [1 * Q + 0, 5 * Q + 3, 4 * Q + 2, 6 * Q + 4, 2 * Q + 1, 3 * Q + 2] := by
  unfold row
  rw [len5 _ (by omega)]
  norm_num [List.range_succ, digit_affine Q 5 (by omega)]

theorem row_6 (Q : ℕ) : row (7 * Q + 6) = [1 * Q + 0, 6 * Q + 5] := by
  unfold row
  rw [len6 _ (by omega)]
  norm_num [List.range_succ, digit_affine Q 6 (by omega)]

theorem row_7 (Q : ℕ) : row (7 * Q + 7) = [1 * (Q + 1) + 0] := by
  unfold row
  rw [len0 _ (by omega)]
  rw [show 7 * Q + 7 = 7 * (Q + 1) by ring]
  simpa [List.range_succ] using digit_affine (Q + 1) 0 (by omega) 0

theorem row_8 (Q : ℕ) : row (7 * Q + 8) = [1 * (Q + 1) + 0] := by
  unfold row
  rw [len1 _ (by omega)]
  rw [show 7 * Q + 8 = 7 * (Q + 1) + 1 by ring]
  norm_num [List.range_succ, digit_affine (Q + 1) 1 (by omega)]


theorem len_pos (b : ℕ) : 1 ≤ len b := by
  have h := Nat.mod_lt b (show 0 < 7 by norm_num)
  interval_cases hb : b % 7
  · rw [len0 b hb]
  · rw [len1 b hb]
  · rw [len2 b hb]; norm_num
  · rw [len3 b hb]; norm_num
  · rw [len4 b hb]; norm_num
  · rw [len5 b hb]; norm_num
  · rw [len6 b hb]; norm_num

/-- The concatenation of the rows `2, ..., N + 1`. -/
noncomputable def F (N : ℕ) : List ℕ := ((List.range N).map fun i => row (i + 2)).flatten

theorem F_add (N M : ℕ) :
    F (N + M) = F N ++ ((List.range M).map fun i => row (N + i + 2)).flatten := by
  unfold F
  rw [List.range_add, List.map_append, List.flatten_append, List.map_map]
  rfl

theorem F_len (N : ℕ) : N ≤ (F N).length := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [F_add, List.length_append]
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    have := len_pos (N + 0 + 2)
    simp only [row, List.length_map, List.length_range] at this ⊢
    omega

/-- The 22 entries of the rows `7Q + 2, ..., 7Q + 8`. -/
def BL (Q : ℕ) : List ℕ := [1 * Q + 0, 2 * Q + 0, 4 * Q + 1, 1 * Q + 0, 3 * Q + 1, 2 * Q + 0, 6 * Q + 2, 4 * Q + 1, 5 * Q + 2, 1 * Q + 0, 4 * Q + 2, 2 * Q + 1, 1 * Q + 0, 5 * Q + 3, 4 * Q + 2, 6 * Q + 4, 2 * Q + 1, 3 * Q + 2, 1 * Q + 0, 6 * Q + 5, 1 * (Q + 1) + 0, 1 * (Q + 1) + 0]

theorem block (Q : ℕ) : ((List.range 7).map fun i => row (7 * Q + i + 2)).flatten = BL Q := by
  rw [show (List.range 7) = [0, 1, 2, 3, 4, 5, 6] from rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show 7 * Q + 0 + 2 = 7 * Q + 2 from rfl, show 7 * Q + 1 + 2 = 7 * Q + 3 from rfl,
    show 7 * Q + 2 + 2 = 7 * Q + 4 from rfl, show 7 * Q + 3 + 2 = 7 * Q + 5 from rfl,
    show 7 * Q + 4 + 2 = 7 * Q + 6 from rfl, show 7 * Q + 5 + 2 = 7 * Q + 7 from rfl,
    show 7 * Q + 6 + 2 = 7 * Q + 8 from rfl, row_2, row_3, row_4, row_5, row_6, row_7, row_8]
  rfl

theorem F_len7 (Q : ℕ) : (F (7 * Q)).length = 22 * Q := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    rw [show 7 * (Q + 1) = 7 * Q + 7 by ring, F_add, List.length_append, ih, block]
    simp [BL]
    ring

theorem a_formula (Q r : ℕ) (hr : r < 22) : a (22 * Q + r + 2) = (BL Q).getD r 0 := by
  have h1 : a (22 * Q + r + 2) = (F (22 * Q + r + 2)).getD (22 * Q + r) 0 := rfl
  have hlen := F_len (22 * Q + r + 2)
  rw [h1, ← List.getD_append _
      (((List.range (7 * Q + 7)).map fun i => row (22 * Q + r + 2 + i + 2)).flatten) 0 _
      (by omega), ← F_add, show 22 * Q + r + 2 + (7 * Q + 7) = 7 * Q + 7 + (22 * Q + r + 2) by ring,
    F_add, F_add, block, List.append_assoc,
    List.getD_append_right _ _ _ _ (by rw [F_len7]; omega), F_len7,
    show 22 * Q + r - 22 * Q = r by omega, List.getD_append _ _ _ _ (by simp [BL]; omega)]

end PA262115

theorem OMA.solution : type_of% @OMA.S_oeis_a262115.main := by
  intro n hn
  obtain ⟨P, r, hr, rfl⟩ : ∃ P r, r < 22 ∧ n = 22 * (P + 2) + r + 2 :=
    ⟨(n - 2) / 22 - 2, (n - 2) % 22, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [show 22 * (P + 2) + r + 2 - 22 = 22 * (P + 1) + r + 2 by omega,
    show 22 * (P + 2) + r + 2 - 44 = 22 * P + r + 2 by omega, PA262115.a_formula _ _ hr,
    PA262115.a_formula _ _ hr, PA262115.a_formula _ _ hr]
  interval_cases r <;> simp [PA262115.BL] <;> omega
