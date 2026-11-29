import OMAStatements.S_oeis_a073610

-- Two primes summing to the odd number 2k + 1 include 2, so the counted p are exactly 2 and 2k - 1,
-- both present iff 2k - 1 is prime (and then distinct).
open OMA.S_oeis_a073610 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073610.main := fun k => by
  have e : ∀ p, (p < 2*k+1 ∧ p.Prime ∧ (2*k+1-p).Prime) ↔ (2*k-1).Prime ∧ (p = 2 ∨ p = 2*k-1) := fun p => by
    constructor
    · rintro ⟨-, hp, hq⟩
      rcases hp.eq_two_or_odd with rfl | h
      · exact ⟨(show 2*k+1-2 = 2*k-1 by omega) ▸ hq, .inl rfl⟩
      rcases hq.eq_two_or_odd with h' | h'
      · obtain rfl : p = 2*k-1 := by omega
        exact ⟨hp, .inr rfl⟩
      · omega
    · rintro ⟨hq, rfl | rfl⟩ <;> have := hq.two_le
      · exact ⟨by omega, Nat.prime_two, (show 2*k+1-2 = 2*k-1 by omega) ▸ hq⟩
      · exact ⟨by omega, hq, by convert Nat.prime_two; omega⟩
  unfold a
  split_ifs with hq
  · rw [show (Finset.range (2*k+1)).filter (fun p => p.Prime ∧ (2*k+1-p).Prime) = {2, 2*k-1} by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, e, hq, true_and]]
    exact Finset.card_pair (by have := hq.two_le; omega)
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp h => hq ((e p).1 ⟨by simpa using hp, h⟩).1)
