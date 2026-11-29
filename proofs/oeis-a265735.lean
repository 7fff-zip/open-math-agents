import OMAStatements.S_oeis_a265735

/-! Each of the infinitely many Dirichlet approximations `q` of `π` gives the term `q.num`, and
`q.den < q.num`, so a bounded set of terms would leave only finitely many such `q`. -/

open OMA.S_oeis_a265735 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265735.main := by
  intro hT
  obtain ⟨B, hB⟩ := hT.bddAbove
  refine Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_pi
    (Set.Finite.of_finite_image (f := fun q : ℚ => (q.num, q.den))
      (((Set.finite_Icc (-1 : ℤ) B).prod (Set.finite_Iic B.toNat)).subset ?_)
      fun a _ b _ h => Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  rintro _ ⟨q, hq, rfl⟩
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have h2 : |Real.pi * q.den - q.num| < 1 / q.den := by
    rw [show Real.pi * q.den - q.num = (Real.pi - q) * q.den by rw [Rat.cast_def]; field_simp,
      abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q.den)]
    calc _ < 1 / (q.den : ℝ) ^ 2 * q.den := by gcongr; exact hq
      _ = _ := by field_simp
  have h5 : q.num ≤ B := hB ⟨q.den, q.den_pos, h2.le⟩
  have := (abs_lt.1 h2).2
  have := Real.pi_gt_three
  have : (q.den : ℝ) < q.num := by nlinarith [(div_le_one (by linarith)).2 hd]
  have : (q.den : ℤ) < q.num := by exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  omega
