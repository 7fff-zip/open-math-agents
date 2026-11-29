import OMAStatements.S_oeis_a077626

-- 1 + 3^n = (k+1)^2 gives k*(k+2) = 3^n, so k = 3^i and k+2 = 3^j; mod 3 forces i = 0, so 3^n = 3.
theorem OMA.solution : type_of% @OMA.S_oeis_a077626.main := by
  refine fun n _ => ⟨?_, fun h => h.symm ▸ ⟨2, rfl⟩⟩
  rintro ⟨_ | k, hm⟩
  · simp at hm
  have e : k * (k + 2) = 3 ^ n := by linarith
  obtain ⟨_ | i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro _ e)
  · exact (Nat.pow_eq_self_iff (by omega)).1 e.symm
  obtain ⟨_ | j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro_left _ e) <;>
  simp [pow_succ] at hj
  omega
