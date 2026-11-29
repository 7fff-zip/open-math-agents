import OMAStatements.S_oeis_a237188

-- Twelve facts q ∣ n → q = 1 ∨ q = n (n one of the six primes, q ∈ {2,3,5,7}) suffice;
-- split on p % 210 and let omega refute each residue other than 29 and 179.
theorem OMA.solution : type_of% @OMA.S_oeis_a237188.main := by
  rintro p ⟨a, b, c, d, e, f⟩ h
  have k := @Nat.Prime.eq_one_or_self_of_dvd
  have := k a 2
  have := k a 3
  have := k a 5
  have := k a 7
  have := k b 7
  have := k c 3
  have := k c 5
  have := k c 7
  have := k d 7
  have := k e 5
  have := k e 7
  have := k f 5
  have := p.mod_lt (by decide : 210 > 0)
  interval_cases h : p % 210 <;> omega
