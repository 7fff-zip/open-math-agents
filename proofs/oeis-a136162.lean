import OMAStatements.S_oeis_a136162

-- One lemma for Q = q*r with q < r primes and (q = 3 -> r = 5): mod 3, a quadruplet forces 3 | Q,
-- so q = 3, or r = 3 and q = 2 (then Q-2 = 4). Part 1 takes r = q+2; part 2 gets r = 5 from the gap.
open OMA.S_oeis_a136162 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a136162.main := by
  have L {q r} : q.Prime → r.Prime → q < r → (q = 3 → r = 5) → (IsPrimeQuad (q * r - 4) ↔ q = 3) :=
    fun hq hr _ h5 => ⟨fun ⟨h1, h2, h3, h4⟩ => by
      have := h1.two_le
      have := h3.eq_one_or_self_of_dvd 3
      have := h4.eq_one_or_self_of_dvd 3
      rcases prime_three.dvd_mul.1 (by omega : 3 ∣ q * r) with h | h
      · have := hq.eq_one_or_self_of_dvd 3 h; omega
      rcases hr.eq_one_or_self_of_dvd 3 h with _ | rfl <;> have := h2.eq_one_or_self_of_dvd 2 <;> omega,
      fun e => by rw [e, h5 e]; norm_num [IsPrimeQuad]⟩
  exact ⟨fun q hq hr => L hq hr (by omega) (by omega), fun q r hq hr hqr hg => L hq hr hqr fun e => by
    have := hr.eq_two_or_odd; by_contra; exact hg 5 (by omega) (by omega) prime_five⟩
