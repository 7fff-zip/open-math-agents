import OMAStatements.S_oeis_a235202

open OMA.S_oeis_a235202 Nat

-- Two mixed-radix places at a time: quat n = n%2 + 4*(n/2%4) + 16*quat (n/2/4), so the base-4 digit of quat n at 4^4 is at most 1.
-- Hence quat n is never 512, while geZero 512 holds (bit 9 only, 9 = 2*4+1, and zeroLf 4 via bit 2 and geZero 1).
theorem L (n : ℕ) : quat n = n % 2 + 4 * (n / 2 % 4) + 16 * quat (n / 2 / 4) := by
  rw [quat, digits24, digits42]; rcases n with _ | _ | n <;> simp [quat, digits24, ofDigits]; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a235202.main) := fun h => by
  obtain h | ⟨n, -, h⟩ := (h 512).1 (by
    rw [geZero]
    intro r h
    obtain rfl : r = 4 := by revert r; decide +kernel
    show zeroLf 4
    rw [zeroLf]
    refine ⟨1, by decide, ?_⟩
    rw [geZero]
    intro r h
    simp [testBit] at h)
  · omega
  have := L n
  have := L (n/2/4)
  have := L (n/2/4/2/4)
  omega
