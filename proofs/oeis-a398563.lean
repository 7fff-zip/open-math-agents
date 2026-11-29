import OMAStatements.S_oeis_a398563

-- p = q + d, p^3 - q^3 = d * cofactor with cofactor > 1, so d is prime; then either q = 2 and
-- (d, d + 2) is a twin pair, or d = 2 and (q, q + 2) is: in both cases p <= B + 3.
open ArithmeticFunction
theorem OMA.solution : type_of% @OMA.S_oeis_a398563.main := fun h => by
  obtain ⟨B, b⟩ := h.bddAbove
  refine (Set.finite_Iic ((B+3)^3)).subset ?_
  rintro _ ⟨⟨-, c⟩, p, q, hp, hq, l, rfl⟩
  refine (Nat.sub_le _ _).trans (Nat.pow_le_pow_left ?_ 3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l.le
  have := hq.two_le
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  have := cardFactors_pos_iff_one_lt.2 (show 1 < d^2 + 3*q*(q+d) by nlinarith)
  rw [show (q+d)^3 - q^3 = d * (d^2 + 3*q*(q+d)) from Nat.sub_eq_of_eq_add (by ring),
    cardFactors_mul (by omega) (by positivity)] at c
  obtain _ | _ | d := d; omega; omega
  have P : (d+1+1).Prime := cardFactors_eq_one_iff_prime.1 (by
    have := cardFactors_pos_iff_one_lt.2 (show 1 < d+1+1 by omega); omega)
  have := P.eq_two_or_odd
  rcases hq.eq_two_or_odd with rfl | _
  · linarith [b ⟨P, by rwa [add_comm]⟩]
  · obtain rfl : d = 0 := by omega
    linarith [b ⟨hq, hp⟩]
