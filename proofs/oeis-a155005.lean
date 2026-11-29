import OMAStatements.S_oeis_a155005

-- n = 3: a 20 = 1125000 would give count 1125000 = 20 (Nat.sInf_mem), but the count is 19 (decide).
open OMA.S_oeis_a155005 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a155005.main) := fun h => by
  have e : a 20 = 1125000 := by simpa using h 3 (by norm_num)
  have : count (a 20) = 20 := (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (show 0 < a 20 by omega))).2
  rw [e, count, show (1125000 : ℕ) = 8 * 9 * 15625 by norm_num, Nat.divisors_mul, Nat.divisors_mul,
    show (15625 : ℕ) = 5 ^ 6 by norm_num, Nat.divisors_prime_pow (by norm_num)] at this
  revert this; decide +kernel
