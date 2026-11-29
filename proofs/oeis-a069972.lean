import OMAStatements.S_oeis_a069972

open OMA.S_oeis_a069972 Finset

-- Both conditions become d(d+1) ∣ 2n (lcm of coprime d, d+1; and T(d) = d(d+1)/2); the extra
-- terms d ∈ (n, 2n] vanish since d(d+1) > 2n there.
theorem OMA.solution : type_of% @OMA.S_oeis_a069972.main := by
  ext n
  simp [lambert, a, ← Nat.lcm_dvd_iff, Nat.Coprime.lcm_eq_mul, triangular, Nat.div_dvd_iff_dvd_mul (Nat.even_mul_succ_self _).two_dvd]
  exact (sum_subset (Icc_subset_Icc_right (by omega)) fun d _ _ => if_neg fun h => by simp_all; nlinarith [Nat.le_of_dvd (by omega) h]).symm
