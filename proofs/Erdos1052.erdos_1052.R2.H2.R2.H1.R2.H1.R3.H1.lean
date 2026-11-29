import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3

-- First proof by @weed1231 (#54810). Shorter proof by @TerryFYL.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hc h
  have strip {d : ℕ} (hd : d * d ∣ F * Q) :=
    hP.dvd_of_squarefree_of_mul_dvd_mul_left (hd.trans h)
  have g := Nat.mul_dvd_mul (Nat.gcd_dvd_left F Q) (Nat.gcd_dvd_right F Q)
  constructor
  · exact ((hc.coprime_dvd_left (strip g)).pow_left 2).dvd_of_dvd_mul_right
      (by simpa only [pow_two] using g.trans h)
  · intro d hd
    exact strip (dvd_mul_of_dvd_left (by simpa only [pow_two] using hd) Q)
