import OMAStatements.S_mo_338523

namespace OMA.P_mo_338523

lemma no_root (x : ℚ) (hx0 : 0 < x) (hx : (x - 1) ^ 3 = x) : False := by
  have hq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hxd : x * x.den = x.num := Rat.mul_den_eq_num x
  have key : ((x.num : ℤ) - x.den) ^ 3 = x.num * (x.den : ℤ) ^ 2 := by
    have e1 : ((x - 1) * x.den) ^ 3 = x * x.den * (x.den : ℚ) ^ 2 := by
      rw [mul_pow, hx]; ring
    rw [sub_mul, one_mul, hxd] at e1
    exact_mod_cast e1
  have hdvd : (x.den : ℤ) ∣ x.num ^ 3 :=
    ⟨3 * x.num ^ 2 - 2 * x.num * x.den + (x.den : ℤ) ^ 2, by linear_combination key⟩
  have hcop : IsCoprime (x.den : ℤ) x.num :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact x.reduced)).symm
  have hunit : IsUnit (x.den : ℤ) := (hcop.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hdvd
  have hden : (x.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.1 hunit with h | h
    · exact h
    · have : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
      omega
  rw [hden] at key
  have hp : 0 < x.num := Rat.num_pos.2 hx0
  set p := x.num
  rcases (by omega : p = 1 ∨ p = 2 ∨ 3 ≤ p) with h | h | h
  · rw [h] at key; norm_num at key
  · rw [h] at key; norm_num at key
  · have h4 : 4 ≤ (p - 1) ^ 2 := by nlinarith
    nlinarith [h4, key]

end OMA.P_mo_338523

theorem OMA.solution : type_of% @OMA.S_mo_338523.main := by
  rintro ⟨φ, hφ⟩
  obtain ⟨⟨x, hx0⟩, hx⟩ := φ.surjective 1
  rw [hφ] at hx
  have h3 : (x - 1) ^ 3 = x := (div_eq_one_iff_eq hx0.ne').1 hx
  exact OMA.P_mo_338523.no_root x hx0 h3
