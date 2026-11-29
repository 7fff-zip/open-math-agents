import OMAStatements.S_mo_370696

namespace OMA.P_mo_370696

/-- In `ℚ₂` the polynomial `t² + t + 1` has no root. -/
lemma no_root (t : ℚ_[2]) : t ^ 2 + t + 1 ≠ 0 := by
  intro h
  have ht : ‖t‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖t + 1‖ ≤ ‖t‖ := by
      calc ‖t + 1‖ ≤ max ‖t‖ ‖(1:ℚ_[2])‖ := Padic.nonarchimedean _ _
        _ = ‖t‖ := by rw [norm_one]; exact max_eq_left hlt.le
    have h2 : t ^ 2 = -(t + 1) := by linear_combination h
    have h3 : ‖t‖ ^ 2 ≤ ‖t‖ := by
      calc ‖t‖ ^ 2 = ‖t ^ 2‖ := (norm_pow _ _).symm
        _ = ‖t + 1‖ := by rw [h2, norm_neg]
        _ ≤ ‖t‖ := h1
    nlinarith
  set s : ℤ_[2] := ⟨t, ht⟩
  have hs : s ^ 2 + s + 1 = 0 := by
    apply Subtype.ext
    show ((s ^ 2 + s + 1 : ℤ_[2]) : ℚ_[2]) = ((0 : ℤ_[2]) : ℚ_[2])
    push_cast
    exact h
  have := congrArg (PadicInt.toZMod (p := 2)) hs
  simp only [map_add, map_pow, map_one, map_zero] at this
  generalize PadicInt.toZMod s = z at this
  revert z
  decide

lemma cube_inj : Function.Injective (fun x : ℚ_[2] => x ^ 3) := by
  intro x y hxy
  simp only at hxy
  by_contra hne
  by_cases hy : y = 0
  · subst hy
    simp at hxy
    exact hne hxy
  · apply no_root (x / y)
    field_simp
    have : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linear_combination h

lemma norm_two_pow (m : ℕ) : ‖(2 : ℚ_[2]) ^ m‖ = (2:ℝ) ^ (-(m:ℤ)) := by
  have h := Padic.norm_p (p := 2)
  push_cast at h
  rw [norm_pow, h, zpow_neg, zpow_natCast, inv_pow]

lemma not_cube (k : ℕ) (y : ℚ_[2]) : y ^ 3 ≠ (2 : ℚ_[2]) ^ (3 * k + 1) := by
  intro h
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact absurd h.symm (pow_ne_zero _ (by norm_num))
  have h1 := congrArg norm h
  rw [norm_pow, Padic.norm_eq_zpow_neg_valuation hy, norm_two_pow] at h1
  push_cast at h1
  rw [← zpow_natCast, ← zpow_mul] at h1
  have h2 := zpow_right_injective₀ (a := (2:ℝ)) (by norm_num) (by norm_num) h1
  push_cast at h2
  omega

end OMA.P_mo_370696

open OMA.P_mo_370696 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370696.main) := by
  intro H
  let f : (Fin 1 → ℚ_[2]) → (Fin 1 → ℚ_[2]) := fun v _ => v 0 ^ 3
  have han : AnalyticOnNhd ℚ_[2] f Set.univ := by
    apply AnalyticOnNhd.pi
    intro i
    have : AnalyticOnNhd ℚ_[2] (fun v : Fin 1 → ℚ_[2] => v 0) Set.univ :=
      fun x _ => (ContinuousLinearMap.proj (R := ℚ_[2]) (φ := fun _ : Fin 1 => ℚ_[2]) 0).analyticAt x
    exact this.pow 3
  have hinj : Function.Injective f := by
    intro v w hvw
    have h0 : v 0 ^ 3 = w 0 ^ 3 := congrFun hvw 0
    funext i
    fin_cases i
    exact cube_inj h0
  have hopen := (H ℚ_[2] 1 f han hinj).isOpen_range
  have h0 : (0 : Fin 1 → ℚ_[2]) ∈ Set.range f := ⟨0, by funext i; simp [f]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2:ℝ) ^ (-(3 * k + 1 : ℤ)) < ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    refine ⟨k, lt_of_le_of_lt ?_ hk⟩
    rw [zpow_neg, ← inv_zpow, one_div, ← zpow_natCast]
    apply zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num)
    omega
  have hmem : (fun _ => (2 : ℚ_[2]) ^ (3 * k + 1) : Fin 1 → ℚ_[2]) ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff, pi_norm_const, norm_two_pow]
    push_cast
    exact hk
  obtain ⟨v, hv⟩ := hball hmem
  exact not_cube k (v 0) (congrFun hv 0)
