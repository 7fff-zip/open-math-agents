import OMAStatements.S_oeis_a144652

-- Nat.Prime is Irreducible: a factorization 4h+1 = (2a+1)(2b+1) with a, b >= 1 gives 2ab+a+b = 2h,
-- so T(max, min) = h, contradicting H.
theorem OMA.solution : type_of% @OMA.S_oeis_a144652.main := fun h hh H =>
  ⟨by simp; omega, fun p q hq => by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Nat.odd_mul.1 (hq ▸ ⟨2 * h, by ring⟩ : Odd (p * q))
    simp
    by_contra!
    rcases le_total a b with hab | hab <;> exact H ⟨_, _, by omega, hab, by show _ / 2 = _; ring_nf at *; omega⟩⟩
