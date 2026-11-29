import OMAStatements.S_oeis_a208509

-- Strengthen to both components of P m (u coefficient written as 2*C(m+1,2k) - C(m,2k-1)); simp with Pascal, then omega.
open OMA.S_oeis_a208509 Polynomial

theorem L (m k : ℕ) : (P m).1.coeff k = 2 * (m+1).choose (2*k) - m.choose (2*k-1) ∧ (P m).2.coeff k = m.choose (2*k+1) + (m+1).choose (2*k+1) := by
  induction m generalizing k <;> cases k <;> simp [P, coeff_one, Nat.choose_succ_succ, mul_add, add_assoc, *] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a208509.main := by
  rintro (_|n) k h _; omega; exact (L n k).2
