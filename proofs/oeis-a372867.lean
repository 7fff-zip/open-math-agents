import OMAStatements.S_oeis_a372867

-- Even n = 2m: take m. Odd n: 3 divides 2^n + 1, so its least prime factor is 2 or 3; it is odd, and 3 is excluded.
theorem OMA.solution : type_of% @OMA.S_oeis_a372867.main := fun n _ h => by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact ⟨m, by rw [pow_mul]; rfl⟩
  have := Nat.minFac_le_of_dvd (by norm_num) (by simpa using (odd_two_mul_add_one m).nat_add_dvd_pow_add_pow 2 1 : 3 ∣ _)
  have := (Nat.minFac_prime (n := 2 ^ (2 * m + 1) + 1) (by simp)).two_le
  have := (Nat.minFac_eq_two_iff (2 ^ (2 * m + 1) + 1)).1 (by omega)
  rw [pow_succ] at this; omega
