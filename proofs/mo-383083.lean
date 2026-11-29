import OMAStatements.S_mo_383083
import Mathlib

namespace MO383083

open OMA.S_mo_383083

lemma Δ_E (n : ℤ) : (E n).Δ = 64 - 432 * (n : ℚ) ^ 2 := by
  simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma c₄_E (n : ℤ) : (E n).c₄ = 48 := by
  simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma not_dvd (n : ℤ) : ¬ (4096 : ℤ) ∣ 64 - 432 * n ^ 2 := by
  intro h
  have h16 : (16 : ℤ) ∣ 4 - 27 * n ^ 2 := by
    have e : (64 : ℤ) - 432 * n ^ 2 = 16 * (4 - 27 * n ^ 2) := by ring
    rw [e] at h
    have h' : (16 : ℤ) * 256 ∣ 16 * (4 - 27 * n ^ 2) := by simpa using h
    have h2 : (256 : ℤ) ∣ 4 - 27 * n ^ 2 := (mul_dvd_mul_iff_left (by norm_num)).mp h'
    exact dvd_trans (by norm_num) h2
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr h16
  push_cast at h3
  generalize (n : ZMod 16) = x at h3
  revert x
  decide

lemma key (n : ℤ) (q : ℚ) (hq : q ≠ 0) (hk : ∃ k : ℤ, (k : ℚ) = q ^ 4 * 48)
    (hj : ∃ j : ℤ, (j : ℚ) = q ^ 12 * (64 - 432 * (n : ℚ) ^ 2)) : 1 ≤ |q| := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨j, hj⟩ := hj
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  -- k * den^4 = num^4 * 48
  have e1 : k * (q.den : ℤ) ^ 4 = q.num ^ 4 * 48 := by
    have : (k : ℚ) * (q.den : ℚ) ^ 4 = (q.num : ℚ) ^ 4 * 48 := by
      rw [← Rat.mul_den_eq_num, hk]; ring
    exact_mod_cast this
  have hd4 : (q.den : ℤ) ^ 4 ∣ 48 := by
    have : (q.den : ℤ) ^ 4 ∣ 48 * q.num ^ 4 := ⟨k, by rw [mul_comm 48, ← e1]; ring⟩
    exact (hcop.pow (m := 4) (n := 4)).dvd_of_dvd_mul_right this
  have hle : (q.den : ℤ) ≤ 2 := by
    by_contra hc
    push Not at hc
    have h3 : (3 : ℤ) ^ 4 ≤ (q.den : ℤ) ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
    have h48 := Int.le_of_dvd (by norm_num) hd4
    linarith
  have hdpos : 0 < q.den := q.den_pos
  have hd2 : q.den ≤ 2 := by exact_mod_cast hle
  interval_cases hd : q.den
  · -- q is an integer
    have hqint : q = (q.num : ℚ) := by
      have := Rat.mul_den_eq_num q
      rw [hd] at this
      simpa using this
    have hnum : q.num ≠ 0 := by
      intro h0; apply hq; rw [hqint, h0]; simp
    rw [hqint, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnum
  · exfalso
    have e2 : j * 2 ^ 12 = q.num ^ 12 * (64 - 432 * n ^ 2) := by
      have : (j : ℚ) * 2 ^ 12 = (q.num : ℚ) ^ 12 * (64 - 432 * (n : ℚ) ^ 2) := by
        rw [← Rat.mul_den_eq_num, hd]; push_cast; rw [mul_pow, hj]; ring
      exact_mod_cast this
    have hcop2 : IsCoprime ((2 : ℤ) ^ 12) (q.num ^ 12) := by
      have : IsCoprime (2 : ℤ) q.num := by simpa [hd] using hcop
      exact this.pow
    have hdiv : (2 : ℤ) ^ 12 ∣ (64 - 432 * n ^ 2) * q.num ^ 12 :=
      ⟨j, by rw [mul_comm _ (q.num ^ 12), ← e2]; ring⟩
    have := hcop2.dvd_of_dvd_mul_right hdiv
    exact not_dvd n (by simpa using this)

theorem sol : type_of% @OMA.S_mo_383083.main := by
  intro n
  refine ⟨⟨⟨0, 0, 0, -1, -n⟩, ?_⟩, ?_⟩
  · ext <;> simp [E]
  · rintro C ⟨W', hW'⟩
    set q : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hqdef
    have hq : q ≠ 0 := Units.ne_zero _
    have hc : ((W'.c₄ : ℤ) : ℚ) = q ^ 4 * 48 := by
      have := congrArg WeierstrassCurve.c₄ hW'
      rw [WeierstrassCurve.map_c₄, WeierstrassCurve.variableChange_c₄, c₄_E, eq_intCast] at this
      exact this
    have hdisc : ((W'.Δ : ℤ) : ℚ) = q ^ 12 * (64 - 432 * (n : ℚ) ^ 2) := by
      have := congrArg WeierstrassCurve.Δ hW'
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.variableChange_Δ, Δ_E, eq_intCast] at this
      exact this
    have h1 := key n q hq ⟨_, hc⟩ ⟨_, hdisc⟩
    rw [WeierstrassCurve.variableChange_Δ, ← hqdef, abs_mul, abs_pow]
    have h12 : 1 ≤ |q| ^ 12 := one_le_pow₀ h1
    nlinarith [abs_nonneg (E n).Δ]

end MO383083

theorem OMA.solution : type_of% @OMA.S_mo_383083.main := MO383083.sol
