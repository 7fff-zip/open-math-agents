import OMAStatements.S_oeis_a102753

open OMA.S_oeis_a102753
open Filter Finset Topology
noncomputable def delta (x : ℝ) := Real.sqrt (x^2+1)-x
noncomputable def mag (n : ℕ) := 1-Real.cos (Real.pi * delta (n+1))
lemma delta_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ delta x := by
  unfold delta
  have hs := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  have hp := Real.sqrt_nonneg (x^2+1)
  nlinarith
lemma delta_le_one (x : ℝ) (hx : 0 ≤ x) : delta x ≤ 1 := by
  unfold delta
  have hs := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  have hp := Real.sqrt_nonneg (x^2+1)
  nlinarith
lemma delta_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : delta y ≤ delta x := by
  have hy : 0 ≤ y := le_trans hx hxy
  have ha := delta_nonneg x hx
  have hb := delta_nonneg y hy
  have hsx := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  have hsy := Real.sq_sqrt (show 0 ≤ y^2+1 by positivity)
  have posx := Real.sqrt_nonneg (x^2+1)
  have posy := Real.sqrt_nonneg (y^2+1)
  unfold delta at *
  by_contra h
  have h1 : Real.sqrt (x^2+1) < Real.sqrt (y^2+1) := by linarith
  nlinarith
lemma mag_anti : Antitone mag := by
  intro i j hij
  have hi : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have hj : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
  have hji : delta ((j:ℝ)+1) ≤ delta ((i:ℝ)+1) := delta_anti hi (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hcos := Real.antitoneOn_cos
    ⟨mul_nonneg Real.pi_nonneg (delta_nonneg _ hj), by nlinarith [delta_le_one ((j:ℝ)+1) hj, Real.pi_pos]⟩
    ⟨mul_nonneg Real.pi_nonneg (delta_nonneg _ hi), by nlinarith [delta_le_one ((i:ℝ)+1) hi, Real.pi_pos]⟩
    (mul_le_mul_of_nonneg_left hji Real.pi_nonneg)
  dsimp [mag]
  linarith
lemma term_even : Function.Even term := by
  intro n
  simp [term]
lemma term_zero : term 0 = -2 := by norm_num [term, Real.cos_pi]
lemma term_pos (n : ℕ) : term ((n+1 : ℕ) : ℤ) = (-1 : ℝ)^n * mag n := by
  have hcos := Real.cos_add_nat_mul_pi (Real.pi * delta ((n:ℝ)+1)) (n+1)
  have heq : Real.pi * delta ((n:ℝ)+1) + ((n+1:ℕ):ℝ)*Real.pi =
      Real.pi * Real.sqrt (((n:ℝ)+1)^2+1) := by push_cast; unfold delta; ring
  rw [heq] at hcos
  rw [show (-1:ℝ)^(n+1) = (-1)^n * -1 by rw [pow_succ]] at hcos
  simp only [term, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, mag]
  have hpi := Real.cos_nat_mul_pi (n+1)
  simp only [Nat.cast_add, Nat.cast_one, pow_succ] at hpi
  rw [mul_comm Real.pi ((n:ℝ)+1), hpi, hcos]
  ring
lemma sum_eq (N : ℕ) : (∑ n ∈ Finset.Icc (-(N:ℤ)) N, term n) =
    2 * (∑ n ∈ Finset.range N, (-1 : ℝ)^n * mag n) - 2 := by
  rw [Finset.sum_Icc_of_even_eq_range term_even N, Finset.sum_range_succ']
  simp only [term_zero, nsmul_eq_mul]
  have he : (∑ i ∈ Finset.range N, term ↑(i+1)) =
      ∑ i ∈ Finset.range N, (-1:ℝ)^i * mag i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact term_pos i
  rw [he]
  simp only [Nat.cast_zero, term_zero]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102753.main) := by
  intro h
  have hlim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (-1:ℝ)^i * mag i)
      atTop (𝓝 ((Real.pi^2/2+2)/2)) := by
    have h' := (h.add_const 2).div_const 2
    convert h' using 1
    ext N
    rw [sum_eq]
    ring
  have hbound := mag_anti.tendsto_le_alternating_series hlim 0
  simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul] at hbound
  have hm : mag 0 ≤ 2 := by
    dsimp [mag]
    norm_num only [Nat.cast_zero, zero_add]
    linarith [Real.neg_one_le_cos (Real.pi * delta 1)]
  nlinarith [Real.pi_gt_three]