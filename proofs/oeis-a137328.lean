import OMAStatements.S_oeis_a137328

-- 2 never appears: greatestK n >= 1 (k < primorialFirst k bounds the set), so the primorial is even
-- and at least 2; then prime n would be even and at least 4.
open OMA.S_oeis_a137328 Finset Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137328.main) := fun h => by
  obtain ⟨n, -, hn : _ - _ = 2⟩ := h 2 prime_two
  have hp : (prime n).Prime := prime_nth_prime _
  have hk (k) : k < primorialFirst k := Nat.lt_two_pow_self.trans_le (by simpa [primorialFirst] using pow_card_le_prod (range k) _ 2 fun i _ => (prime_nth_prime i).two_le)
  have h1 : 1 ≤ greatestK n := le_csSup ⟨_, fun k h => (hk k).le.trans h⟩ (by simpa [primorialFirst] using hp.two_le)
  have := hk (greatestK n)
  have : 2 ∣ primorialFirst (greatestK n) := nth_prime_zero_eq_two ▸ dvd_prod_of_mem _ (mem_range.2 h1)
  have := hp.eq_two_or_odd
  omega
