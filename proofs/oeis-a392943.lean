import OMAStatements.S_oeis_a392943
import Mathlib

/-! In such a triangle every side is even: by the law of cosines `(2R)^2 - c^2` is the square of
`R (a^2 + b^2 - c^2) / (a b)`, and a sum of two integer squares equal to `4R^2` has even terms. -/

theorem OMA.A392943.e {a b c r : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a * b * c) ^ 2 = r ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))) :
    2 ∣ c := by
  have := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at this
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.1 (⟨r * (a ^ 2 + b ^ 2 - c ^ 2) / (a * b), by
    push_cast; field_simp; linear_combination -this⟩ : IsSquare ((((2 * r) ^ 2 - c ^ 2 : ℤ)) : ℚ))
  by_contra hc
  obtain ⟨u, rfl⟩ := Int.not_even_iff_odd.1 (mt even_iff_two_dvd.1 hc)
  rcases Int.even_or_odd w with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> ring_nf at hw <;> omega

open OMA.S_oeis_a392943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392943.main := by
  rintro ⟨a, b, c, K, R, ha, hb, hc, -, -, -, hg, -, hK, -, hR⟩
  dsimp [hasArea] at hK
  have h : ((a : ℤ) * b * c) ^ 2 = R ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by
    rw [← (by exact_mod_cast hR : 4 * (R : ℤ) * K = a * b * c)]
    linear_combination (R : ℤ) ^ 2 * hK
  have := Nat.dvd_gcd (Nat.dvd_gcd (Int.ofNat_dvd.1 (OMA.A392943.e (a := c) (b := b) (c := a) (r := R) (by positivity)
    (by positivity) (by linear_combination h))) (Int.ofNat_dvd.1 (OMA.A392943.e (a := a) (b := c) (c := b) (r := R)
    (by positivity) (by positivity) (by linear_combination h)))) (Int.ofNat_dvd.1 (OMA.A392943.e
    (by positivity) (by positivity) h))
  simp [hg] at this
