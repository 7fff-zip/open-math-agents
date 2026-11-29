import OMAReductions.R_Erdos100_erdos_100_R1

-- Step Erdos100.erdos_100.R1.H1: hypothesis H1 of reduction Erdos100.erdos_100.R1
-- Credit: @Oceanswave
-- Take C = 1 / K. For n ≥ N the hypothesis gives p, q ∈ A with n < K * dist p q, and
-- dist p q ≤ diam A since a finite set is bounded.

theorem OMA.solution : OMA.R_Erdos100_erdos_100_R1.H1 := by
  rintro ⟨K, N, hK, h⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / K, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn A hA hsep => ?_⟩
  obtain ⟨p, hp, q, hq, hlt⟩ := h n hn A hA hsep
  have hb : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) := A.finite_toSet.isBounded
  have hd : dist p q ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.dist_le_diam_of_mem hb (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
  have h1 : (n : ℝ) / K < dist p q := by
    rw [div_lt_iff₀ hKpos]
    linarith
  rw [gt_iff_lt, one_div_mul_eq_div]
  linarith
