import OMAStatements.S_oeis_a333197

-- Write k = 2^i * m with m odd. If m = 1 take p = 3, j = 0. Else m is prime (an odd nonprime m > 1
-- would have an even prime neighbour, so m = 3), i > 0 since k is not prime, and 2m | k gives 2m +- 1 prime.
theorem OMA.solution : type_of% @OMA.S_oeis_a333197.main := fun k ⟨h1, h2, h3⟩ => by
  obtain ⟨i, m, ⟨r, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have H := fun d a => h3 d (Nat.mem_divisors.2 ⟨a, by omega⟩)
  iterate 4 right
  rcases r with _ | r
  · exact ⟨i, 0, 3, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hp : (2 * (r + 1) + 1).Prime := by
    by_contra hp
    obtain q | q := H _ (dvd_mul_left _ _) hp <;> have := q.eq_two_or_odd <;> exact hp (by convert Nat.prime_three; omega)
  rcases i with _ | i
  · simp_all
  exact ⟨i + 1, 1, _, ⟨hp, (H _ ⟨2 ^ i, by ring⟩ (by simp [Nat.prime_mul_iff])).symm⟩, by omega, by simp⟩
