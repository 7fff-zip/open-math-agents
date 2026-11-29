import OMAStatements.S_oeis_a063140

-- Rewrite the e.g.f. as C 20 + X + C 24 * (exp * X) - C 20 * exp; coefficient n + 2 is 24/(n+1)! - 20/(n+2)!,
-- which equals (24(n+2) - 20)/(n+2)!.
open OMA.S_oeis_a063140 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a063140.main := by
  rw [show (20 + X + 4 * exp ℚ * (6 * X - 5) : ℚ⟦X⟧) = C 20 + X + C 24 * (exp ℚ * X) - C 20 * exp ℚ by simp only [map_ofNat]; ring]
  ext (_|_|n) <;> simp [a, coeff_X, coeff_succ_mul_X, Nat.factorial_succ] <;> field_simp <;> ring_nf
