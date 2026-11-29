import OMAReductions.R_Erdos1052_erdos_1052_R9

-- Step Erdos1052.erdos_1052.R9.H1: the primes 3, 5, 7, 11, 13 contribute exactly, and a telescoping bound gives at most 28/27 for all odd k >= 15; the total is below 5/4

namespace OMA.P_Erdos1052_oddsquares

-- One step of the telescoping bound over odd k = 15 + 2 y: (2k-3)/(2k-2) * (1 + 1/k^2) <= (2k+1)/(2k+2).
theorem step_ineq (y : ℝ) (hy : 0 ≤ y) :
    28 / 27 * ((27 + 4 * y) / (28 + 4 * y)) * (1 + 1 / (15 + 2 * y) ^ 2) ≤
      28 / 27 * ((27 + 4 * (y + 1)) / (28 + 4 * (y + 1))) := by
  have h1 : (0 : ℝ) < 28 + 4 * y := by linarith
  have h2 : (0 : ℝ) < 28 + 4 * (y + 1) := by linarith
  have h3 : (0 : ℝ) < 15 + 2 * y := by linarith
  have key : 28 / 27 * ((27 + 4 * (y + 1)) / (28 + 4 * (y + 1))) -
      28 / 27 * ((27 + 4 * y) / (28 + 4 * y)) * (1 + 1 / (15 + 2 * y) ^ 2)
      = 28 / 27 * ((36 + 4 * y) / ((28 + 4 * y) * (28 + 4 * (y + 1)) * (15 + 2 * y) ^ 2)) := by
    field_simp
    ring
  have hpos : (0 : ℝ) ≤
      28 / 27 * ((36 + 4 * y) / ((28 + 4 * y) * (28 + 4 * (y + 1)) * (15 + 2 * y) ^ 2)) :=
    mul_nonneg (by norm_num)
      (div_nonneg (by linarith) (le_of_lt (mul_pos (mul_pos h1 h2) (pow_pos h3 2))))
  linarith

theorem tele (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) ≤
      28 / 27 * ((27 + 4 * (N : ℝ)) / (28 + 4 * (N : ℝ))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have h2 : (0 : ℝ) ≤ 1 + 1 / ((15 + 2 * (N : ℝ)) ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih h2
    have h4 := step_ineq (N : ℝ) (Nat.cast_nonneg N)
    push_cast
    linarith

-- Any finite set of odd k >= 15 has product of 1 + 1/k^2 at most 28/27.
theorem bigbound (W : Finset ℕ) (hW : ∀ k ∈ W, 15 ≤ k ∧ k % 2 = 1) :
    ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) ≤ 28 / 27 := by
  have hinj : Set.InjOn (fun k : ℕ => (k - 15) / 2) (W : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ W := hx
    have hy' : y ∈ W := hy
    have h1 := hW x hx'
    have h2 := hW y hy'
    have h3 : (x - 15) / 2 = (y - 15) / 2 := hxy
    omega
  have e1 : ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) =
      ∏ j ∈ W.image (fun k : ℕ => (k - 15) / 2), (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl (fun k hk => ?_)
    show 1 + (((k ^ 2 : ℕ) : ℝ))⁻¹ = 1 + 1 / ((15 + 2 * ((((k - 15) / 2 : ℕ)) : ℝ)) ^ 2)
    have h1 := hW k hk
    have hk' : k = 15 + 2 * ((k - 15) / 2) := by omega
    have hk'' : (k : ℝ) = 15 + 2 * (((k - 15) / 2 : ℕ) : ℝ) := by exact_mod_cast hk'
    rw [← hk'', one_div, Nat.cast_pow]
  obtain ⟨M, hM⟩ := (W.image (fun k : ℕ => (k - 15) / 2)).exists_nat_subset_range
  rw [e1]
  have hmono : ∏ j ∈ W.image (fun k : ℕ => (k - 15) / 2), (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) ≤
      ∏ j ∈ Finset.range M, (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) :=
    Finset.prod_le_prod_of_subset_of_one_le hM (fun j _ => by positivity) (fun j _ _ => by
      have h0 : (0 : ℝ) ≤ 1 / ((15 + 2 * (j : ℝ)) ^ 2) := by positivity
      linarith)
  have ht := tele M
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hfrac : (27 + 4 * (M : ℝ)) / (28 + 4 * (M : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

-- Split at 15: the primes 3, 5, 7, 11, 13 are handled exactly, the rest by the telescoping bound.
theorem step : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    ∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) < 5 / 4 := by
  intro S hS
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun p => p < 15)
    (fun p : ℕ => 1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)
  have hbig : ∏ p ∈ S.filter (fun p => ¬ p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ 28 / 27 := by
    apply bigbound
    intro k hk
    obtain ⟨hkS, hk15⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpr, hp2⟩ := hS k hkS
    rcases hpr.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨by omega, h⟩
  have hsmall : ∏ p ∈ S.filter (fun p => p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤
      10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169) := by
    have hG : ∀ p ∈ S.filter (fun p => p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) =
        (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else 1) := by
      intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hp2⟩ := hS p hpS
      have hc : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p <;> first | omega | (exfalso; revert hpr; norm_num; done)
      rw [if_pos hc]
    rw [Finset.prod_congr rfl hG]
    have hsub : S.filter (fun p => p < 15) ⊆ Finset.range 15 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub
      (f := fun p : ℕ => (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then
        (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else 1))
      (fun p _ => by split_ifs <;> positivity)
      (fun p _ _ => by
        split_ifs
        · have h0 : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ)⁻¹ := by positivity
          linarith
        · exact le_rfl)
    have hval : ∏ p ∈ Finset.range 15, (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then
        (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else (1 : ℝ)) =
        10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169) := by
      norm_num [Finset.prod_range_succ]
    exact le_trans hle (le_of_eq hval)
  have hb0 : (0 : ℝ) ≤ ∏ p ∈ S.filter (fun p => ¬ p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  rw [← hsplit]
  calc _ ≤ (10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169)) * (28 / 27) :=
        mul_le_mul hsmall hbig hb0 (by norm_num)
    _ < 5 / 4 := by norm_num

end OMA.P_Erdos1052_oddsquares

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9.H1 :=
  OMA.P_Erdos1052_oddsquares.step
