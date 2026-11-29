import OMAStatements.S_oeis_a002104

-- First proof: @caa1982 (#25001). Lean statement: @divmxnd0x (#19314).
open OMA.S_oeis_a002104 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a002104.main := by
  let c (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ)
  have shifted (n : ℕ) : a n = ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * (k.factorial : ℤ) := by
    rw [a, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [Nat.add_comm 1]
  -- Pascal's identity gives the first difference as a sum of falling factorials.
  have ha (n : ℕ) : a (n + 1) = a n + c n := by
    rw [shifted, shifted]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun k => (n.choose (k + 1) : ℤ) * (k.factorial : ℤ)),
      Nat.choose_succ_self]
    simp [c, Nat.descFactorial_eq_factorial_mul_choose, mul_comm, add_comm]
  have hc (n : ℕ) : c (n + 1) = (n + 1) * c n + 1 := by
    dsimp only [c]
    rw [sum_range_succ', mul_sum]
    simp only [Nat.descFactorial_zero, Nat.succ_descFactorial_succ,
      Nat.cast_mul, Nat.cast_one, Nat.cast_add, add_comm]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    Nat.add_sub_cancel, ha, hc, Nat.cast_add, Nat.cast_ofNat]
  ring
