import OMAStatements.S_oeis_a390112

/-!
The original disproof by @npnelson uses the counterexample 10000 and the
invariance of the absolute alternating sum under zero blocks. Here division of
the decimal exponent by three gives the block bound for every power of ten.
-/

open OMA.S_oeis_a390112

private theorem stripZeros (q : ℕ) (l : List ℕ) :
    (alternating (List.replicate q 0 ++ l)).natAbs = (alternating l).natAbs := by
  induction q with
  | zero => simp
  | succ q ih => simpa [List.replicate_succ, alternating] using ih

/-- In base 1000, every power of ten has only one nonzero block. -/
private theorem tenPowBlocks (t : ℕ) : blockSum (10 ^ t) ≤ 100 := by
  have digits : (10 : ℕ) ^ (t % 3) ≤ 100 :=
    Nat.pow_le_pow_right (by decide) (by omega : t % 3 ≤ 2)
  have shift : (10 : ℕ) ^ t = 1000 ^ (t / 3) * 10 ^ (t % 3) := by
    change _ = (10 ^ 3) ^ (t / 3) * 10 ^ (t % 3)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [blockSum, shift, Nat.digits_base_pow_mul (by decide) (by positivity), stripZeros,
    Nat.digits_of_lt _ _ (by positivity) (by omega)]
  simpa [alternating] using digits

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390112.main) := by
  intro h
  obtain ⟨b, _, hb⟩ := h (10 ^ 4) (by
    intro k _ he
    change 10 ^ 4 = (10 ^ 3) ^ k at he
    rw [← pow_mul] at he
    have := Nat.pow_right_injective (by decide : 2 ≤ 10) he
    omega)
  rw [← pow_mul] at hb
  have := tenPowBlocks (4 * b)
  omega
