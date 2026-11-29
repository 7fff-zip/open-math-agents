import OMAStatements.S_oeis_a157931

-- Part 1 is left as a named goal ?h and reused inside part 2; an odd sum of two primes has a summand 2.
theorem OMA.solution : type_of% @OMA.S_oeis_a157931.main := by
  refine ⟨?h, fun hG n => ⟨fun ⟨hs, hp⟩ => ⟨hp, n.even_or_odd.imp_right fun ho => ⟨_, (?h n ho).1 hs, by have := ((?h n ho).1 hs).pos; omega⟩⟩,
    fun ⟨⟨p, q, hp, hq, e⟩, h'⟩ => ⟨h'.elim (hG n (by nlinarith [hp.two_le, hq.two_le])) fun ⟨r, hr, e'⟩ => ⟨r, 2, hr, by decide, e' ▸ rfl⟩, p, q, hp, hq, e⟩⟩⟩
  exact fun n ⟨c, hc⟩ => ⟨by
      rintro ⟨p, q, hp, hq, rfl⟩
      obtain rfl | h := hp.eq_two_or_odd <;> obtain rfl | h := hq.eq_two_or_odd <;> first | simpa | omega,
     fun h => ⟨_, 2, h, by decide, by have := h.pos; omega⟩⟩
