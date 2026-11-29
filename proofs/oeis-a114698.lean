import OMAStatements.S_oeis_a114698

-- G.f.: compare coefficients at 0, 1, 2 and n + 3; turning numerals into C constants lets simp evaluate them.
-- Recurrence: unfold the formula, split the ifs, omega.
open OMA.S_oeis_a114698 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114698.main :=
  ⟨by ext (_|_|_|n) <;> simp [a, sq, mul_sub, ← mul_assoc, coeff_succ_mul_X, ← map_ofNat C] <;> ring_nf,
   fun k _ => by unfold a; split_ifs <;> omega⟩
