import OMAStatements.S_oeis_a174349

-- Split i = 0, 1, j+2. For j+2 both primes are odd (2x+1 and 2y+1), the later is larger, so n = y - x.
open OMA.S_oeis_a174349 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a174349.main := by
  rintro (_|_|j) <;> simp [row, prime]
  · omega
  have := nth_strictMono (p := Nat.Prime) infinite_setOfPred_prime (j+1).lt_add_one
  have := add_two_le_nth_prime (j+1)
  have ⟨x, _⟩ := (prime_nth_prime (j+1)).odd_of_ne_two (by omega)
  have ⟨y, _⟩ := (prime_nth_prime (j+1+1)).odd_of_ne_two (by omega)
  exact ⟨y - x, by omega⟩
