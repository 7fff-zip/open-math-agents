import OMAStatements.S_oeis_a281428

namespace OMA.P_oeis_a281428

open PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a281428 (A a)

variable {R : Type*} [CommRing R]

private theorem liftRoot (f : Polynomial R⟦X⟧) (hf : f.Monic) (b : R⟦X⟧)
    (h : constantCoeff (f.eval b) = 0) (h' : IsUnit (f.derivative.eval b)) :
    ∃ y, f.eval y = 0 ∧ constantCoeff y = constantCoeff b := by
  let I : Ideal R⟦X⟧ := Ideal.span {X}
  have hm : ∀ z : R⟦X⟧, z ∈ I ↔ constantCoeff z = 0 := by
    intro z
    change z ∈ Ideal.span {X} ↔ _
    rw [Ideal.mem_span_singleton, X_dvd_iff]
  obtain ⟨y, hy, hb⟩ := HenselianRing.is_henselian (I := I) f hf b
    ((hm _).2 h) (h'.map (Ideal.Quotient.mk I))
  exact ⟨y, hy, sub_eq_zero.mp (by simpa only [map_sub] using (hm _).1 hb)⟩

/-- Lift the coordinate with (x = u - u^3/3), then choose (c) with ((1-u^2)c^2 = 1). -/
private theorem series (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    ∃ c s : R⟦X⟧, constantCoeff c = 1 ∧
      derivative R c = s * c ^ 4 ∧ derivative R s = c ^ 5 ∧ s ^ 2 = c ^ 2 - 1 := by
  have h2 : IsUnit (2 : R⟦X⟧) := by simpa only [map_ofNat] using h₂.map (C : R →+* R⟦X⟧)
  have h3 : IsUnit (3 : R⟦X⟧) := by simpa only [map_ofNat] using h₃.map (C : R →+* R⟦X⟧)
  let f : Polynomial R⟦X⟧ :=
    Polynomial.X ^ 3 + (Polynomial.C (-3) * Polynomial.X + Polynomial.C (3 * X))
  have hf : f.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (show (0 : WithBot ℕ) < 3 by decide)
  obtain ⟨u, hu, hu0⟩ := liftRoot f hf 0 (by simp [f]) (by simpa [f] using h3.neg)
  have hu0' : constantCoeff u = 0 := by simpa using hu0
  have hu' : u ^ 3 + (-3 * u + 3 * X) = 0 := by simpa [f] using hu
  have hb : IsUnit (1 - u ^ 2) := by
    rw [isUnit_iff_constantCoeff]
    simp [hu0']
  obtain ⟨b, hb⟩ := hb
  let w : R⟦X⟧ := ↑b⁻¹
  have hw : (1 - u ^ 2) * w = 1 := by rw [← hb]; simp [w]
  have hw0 : constantCoeff w = 1 := by
    simpa [hu0'] using congrArg (constantCoeff : R⟦X⟧ →+* R) hw
  let g : Polynomial R⟦X⟧ := Polynomial.X ^ 2 - Polynomial.C w
  obtain ⟨c, hc, hc0⟩ := liftRoot g (Polynomial.monic_X_pow_sub_C w (by decide)) 1
    (by simp [g, hw0]) (by simpa [g, one_add_one_eq_two] using h2)
  have hc0' : constantCoeff c = 1 := by simpa using hc0
  have hc' : c ^ 2 = w := sub_eq_zero.mp (by simpa [g] using hc)
  have hrel : (1 - u ^ 2) * c ^ 2 = 1 := by rw [hc', hw]
  have hdu : derivative R u = c ^ 2 := by
    have hd := congrArg (derivative R) hu'
    simp only [map_add, derivative_pow, Derivation.leibniz, smul_eq_mul,
      map_neg, show derivative R (3 : R⟦X⟧) = 0 from (derivative R).map_natCast 3, derivative_X, map_zero] at hd
    have he : (3 : R⟦X⟧) * (derivative R u - c ^ 2) = 0 := by
      linear_combination -c ^ 2 * hd - 3 * derivative R u * hrel
    exact sub_eq_zero.mp ((h3.mul_left_cancel (c := (0 : R⟦X⟧))) (by simpa using he))
  have hdc : derivative R c = u * c ^ 5 := by
    have hd := congrArg (derivative R) hrel
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero,
      derivative_pow, hdu] at hd
    have he : (2 : R⟦X⟧) * (derivative R c - u * c ^ 5) = 0 := by
      linear_combination c * hd - 2 * derivative R c * hrel
    exact sub_eq_zero.mp ((h2.mul_left_cancel (c := (0 : R⟦X⟧))) (by simpa using he))
  refine ⟨c, u * c, hc0', ?_, ?_, ?_⟩
  · rw [hdc]; ring
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdc, hdu]
    linear_combination -c ^ 3 * hrel
  · linear_combination -hrel

private theorem second (c s : R⟦X⟧)
    (hc : derivative R c = s * c ^ 4) (hs : derivative R s = c ^ 5)
    (hr : s ^ 2 = c ^ 2 - 1) (k : ℕ) :
    derivative R (derivative R (c ^ k)) =
      ((k : ℤ) * ((k : ℤ) + 4)) • c ^ (k + 8) -
      ((k : ℤ) * ((k : ℤ) + 3)) • c ^ (k + 6) := by
  cases k with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ k =>
    have hfirst : derivative R (c ^ (k + 1)) = C ((k : R) + 1) * (s * c ^ (k + 4)) := by
      rw [derivative_pow, hc, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one, pow_add]
      ring
    rw [hfirst]
    simp only [Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero,
      derivative_pow, hc, hs, show k + 4 - 1 = k + 3 by omega]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, zsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_natCast, map_one, pow_add]
    -- Pair the two factors of s before replacing their square.
    linear_combination ((k : R⟦X⟧) + 1) * ((k : R⟦X⟧) + 4) *
      c ^ k * c ^ 7 * hr

private theorem recurrence (c s : R⟦X⟧) (hc0 : constantCoeff c = 1)
    (hc : derivative R c = s * c ^ 4) (hs : derivative R s = c ^ 5)
    (hr : s ^ 2 = c ^ 2 - 1) (n k : ℕ) :
    constantCoeff ((derivative R)^[2 * n] (c ^ k)) = (A n k : R) := by
  let D : Module.End ℤ R⟦X⟧ := (derivative R).toLinearMap.restrictScalars ℤ
  change constantCoeff (D^[2 * n] (c ^ k)) = _
  simp only [← Module.End.pow_apply]
  induction n generalizing k with
  | zero => simp [A, hc0]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    change constantCoeff ((D ^ (2 * n)) (derivative R (derivative R (c ^ k)))) = _
    rw [second c s hc hs hr]
    simp only [map_sub, map_zsmul, ih]
    simp only [A, Int.cast_sub, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat, Int.cast_natCast, zsmul_eq_mul]

end OMA.P_oeis_a281428

theorem OMA.solution : type_of% @OMA.S_oeis_a281428.main := by
  intro N h₂ h₃
  have hN : 0 < N := by
    by_contra! h
    exact h₂ (Nat.eq_zero_of_le_zero h ▸ dvd_zero 2)
  have unit2 : IsUnit (2 : ZMod N) :=
    (ZMod.isUnit_iff_coprime 2 N).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h₂)
  have unit3 : IsUnit (3 : ZMod N) :=
    (ZMod.isUnit_iff_coprime 3 N).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h₃)
  obtain ⟨c, s, hc0, hc, hs, hr⟩ := OMA.P_oeis_a281428.series unit2 unit3
  refine ⟨N, fun n hn => ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  have h := OMA.P_oeis_a281428.recurrence c s hc0 hc hs hr n 1
  rw [pow_one, PowerSeries.constantCoeff_iterate_derivative] at h
  have hz : (↑(Nat.factorial (2 * n)) : ZMod N) = 0 := by
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hN (show N ≤ 2 * n by omega)
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hz, zero_mul] at h
  exact h.symm
