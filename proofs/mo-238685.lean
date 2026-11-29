import OMAStatements.S_mo_238685

namespace OMA.S_mo_238685

/-- A relation between relatively prime coefficients over a flat algebra
is a linear combination of relations over the base ring. -/
theorem flat_dvd {R S : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    {a b : R} (hab : IsRelPrime a b) {u v : S}
    (h : algebraMap R S a * v = algebraMap R S b * u) : algebraMap R S a ∣ u := by
  classical
  have rel : ∑ i : Fin 2, (![a, -b] i) • (![v, u] i) = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, ← sub_eq_add_neg, neg_mul] using sub_eq_zero.mpr h
  obtain ⟨k, c, y, hsum, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := S) (f := ![a, -b]) (x := ![v, u]) rel
  change algebraMap R S a ∣ ![v, u] (1 : Fin 2)
  rw [hsum]
  apply Finset.dvd_sum
  intro j _
  have eq : a * c 0 j = b * c 1 j := by
    apply sub_eq_zero.mp
    simpa [Fin.sum_univ_two, neg_mul, ← sub_eq_add_neg] using hc j
  have hd : a ∣ c 1 j := hab.dvd_of_dvd_mul_left ⟨c 0 j, eq.symm⟩
  rw [Algebra.smul_def]
  exact dvd_mul_of_dvd_left (map_dvd (algebraMap R S) hd) _

end OMA.S_mo_238685

theorem OMA.solution : type_of% @OMA.S_mo_238685.main := by
  classical
  intro n f g h hh q
  let R := MvPolynomial (Fin n) ℂ
  let S := MvPowerSeries (Fin n) ℂ
  let φ := algebraMap R S
  have hφ (p : R) : φ p = (p : S) := by
    change MvPowerSeries.map (RingHom.id ℂ) (p : S) = (p : S)
    rw [MvPowerSeries.map_id]
    rfl
  have hdiv {a b : R} (hd : a ∣ b) : (a : S) ∣ (b : S) := by
    simpa only [← hφ] using map_dvd φ hd
  obtain ⟨hhf, hhg⟩ := (hh h).mp dvd_rfl
  refine ⟨fun hd ↦ ⟨hd.trans (hdiv hhf), hd.trans (hdiv hhg)⟩, ?_⟩
  rintro ⟨hqf, hqg⟩
  by_cases hf : f = 0
  · exact hqg.trans (hdiv ((hh g).mpr ⟨hf ▸ dvd_zero _, dvd_rfl⟩))
  obtain ⟨a, hfa⟩ := hhf
  obtain ⟨b, hgb⟩ := hhg
  have hh0 : h ≠ 0 := fun hz ↦ hf (by simp [hfa, hz])
  have ha : a ≠ 0 := fun hz ↦ hf (by simp [hfa, hz])
  have hab : IsRelPrime a b := by
    intro z hza hzb
    have hd : h * z ∣ h := (hh _).mpr
      ⟨hfa ▸ mul_dvd_mul_left h hza, hgb ▸ mul_dvd_mul_left h hzb⟩
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hh0).mp (by simpa using hd))
  let : Module.Flat R S :=
    Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) ℂ).toLinearEquiv
  obtain ⟨u, hu⟩ := hqf
  obtain ⟨v, hv⟩ := hqg
  have eu : φ h * φ a = q * u := by
    rw [← map_mul, ← hfa, hφ]
    exact hu
  have ev : φ h * φ b = q * v := by
    rw [← map_mul, ← hgb, hφ]
    exact hv
  have hA : φ a ≠ 0 := (hφ a) ▸ (MvPolynomial.coe_eq_zero_iff.not.mpr ha)
  have hq : q ≠ 0 := by
    intro hz
    exact hf (MvPolynomial.coe_eq_zero_iff.mp (by simpa [hz] using hu))
  have rel : φ a * v = φ b * u := by
    apply mul_left_cancel₀ hq
    calc
      q * (φ a * v) = φ a * (q * v) := by ring
      _ = φ b * (q * u) := by rw [← ev, ← eu]; ring
      _ = q * (φ b * u) := by ring
  obtain ⟨w, hw⟩ := OMA.S_mo_238685.flat_dvd hab rel
  refine ⟨w, ?_⟩
  rw [← hφ]
  apply mul_right_cancel₀ hA
  calc
    φ h * φ a = q * u := eu
    _ = q * w * φ a := by rw [hw]; ring
