import OMAStatements.S_oeis_a196079

-- Fibers are bounded: z divides phi z * prod of its prime factors, each at most phi z + 1.
-- Then sInf <= x, y <= sSup with x /= y gives a positive width.
open OMA.S_oeis_a196079 Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a196079.main := by
  rintro hC t ⟨x, hx, hxt⟩
  have ⟨y, hy, hyx, hyt⟩ := hC x hx
  have h {z} (h : z ∈ fiber t) : _ ∧ _ := ⟨Nat.sInf_le h, le_csSup ⟨t * ∏ p ∈ Icc 1 (t + 1), p, fun z h => h.2 ▸ le_of_dvd (by simp [h.1]; intros; omega) (dvd_trans ⟨_, totient_mul_prod_primeFactors z⟩ (mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ fun p hp => mem_Icc.2 (by
    have ⟨q, d, _⟩ := mem_primeFactors.1 hp
    have := q.two_le; have := totient_prime q ▸ le_of_dvd (totient_pos.2 h.1) (totient_dvd_of_dvd d); omega))))⟩ h⟩
  have := h ⟨hx, hxt⟩
  have := h ⟨hy, hyt ▸ hxt⟩
  rw [width]; omega
