import OMAStatements.S_oeis_a063168

-- Recurrence: case split on the ifs of a. G.f.: expand (1 - X)^2 and read off coefficients 0..3 and n + 4.
open OMA.S_oeis_a063168 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a063168.main :=
  ⟨fun n => by unfold a; split_ifs <;> omega,
    by ext (_|_|_|_|n) <;> simp [sq, mul_sub, ← mul_assoc, a, ← map_ofNat C, coeff_X] <;> ring⟩
