import OMAStatements.S_mse_622434

-- A face diagonal d of a cube with edge a > 0 satisfies d ^ 2 = 2 * a ^ 2.
-- The exponent of 2 is even on the left and odd on the right.
theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  rintro a ⟨ha, -, -, ⟨d, hd⟩, -⟩
  have := congrArg (·.factorization 2) hd
  simp [Nat.factorization_mul, ha.ne', ← two_mul, Nat.prime_two.factorization_self] at this
  omega
