import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

/-! If a prime does not divide A, cancel A² before multiplying the divisibilities in Y. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  intro A Y hA hY h p hp
  obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hpa : p ∣ A
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa 3) _
  have hpy : p ∣ Y := prime.dvd_of_dvd_pow
    ((prime.dvd_mul.mp hd).resolve_left fun ha => hpa (prime.dvd_of_dvd_pow ha))
  have hd2 := h p (prime.mem_primeFactors (hpy.mul_left (A ^ 2)) (by positivity))
  have hy2 := ((prime.coprime_iff_not_dvd.mpr hpa).pow 2 2).dvd_of_dvd_mul_left hd2
  rw [pow_succ, pow_two Y]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hy2 hpy) _
