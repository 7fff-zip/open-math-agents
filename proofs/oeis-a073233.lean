import OMAStatements.S_oeis_a073233

open Real IntermediateField

theorem OMA.solution : type_of% @OMA.S_oeis_a073233.main := by
  intro hSSC
  have hp : 1 < π := by linarith [Real.pi_gt_three]
  have hlog : 0 < log π := log_pos hp
  let z : Fin 3 → ℂ := ![(π : ℂ) * Complex.I, (log π : ℝ), (log π * π : ℝ)]
  let b : Fin 3 → ℂ := ![(log π : ℝ), (π : ℝ), (π ^ π : ℝ)]
  have he0 : Complex.exp (z 0) = -1 := Complex.exp_pi_mul_I
  have he1 : Complex.exp (z 1) = b 1 := by
    change Complex.exp ((log π : ℝ) : ℂ) = (π : ℂ)
    rw [← Complex.ofReal_exp, exp_log pi_pos]
  have he2 : Complex.exp (z 2) = b 2 := by
    change Complex.exp ((log π * π : ℝ) : ℂ) = ((π ^ π : ℝ) : ℂ)
    rw [← Complex.ofReal_exp, rpow_def_of_pos pi_pos]
  have lin : LinearIndependent ℚ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro q h i
    simp only [Fin.sum_univ_three, Rat.smul_def] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [z, Complex.add_im, Complex.mul_im, Complex.mul_re] at him
    simp [z, Complex.add_re, Complex.mul_re, Complex.mul_im] at hre
    have q0 : q 0 = 0 := him
    have rel : (q 1 : ℝ) + (q 2 : ℝ) * π = 0 := by
      have : ((q 1 : ℝ) + (q 2 : ℝ) * π) * log π = 0 := by linarith only [hre]
      exact (mul_eq_zero.mp this).resolve_right hlog.ne'
    have q2 : q 2 = 0 := by
      by_contra hn
      have hn' : (q 2 : ℝ) ≠ 0 := by exact_mod_cast hn
      apply irrational_pi.ne_rat (-q 1 / q 2)
      push_cast
      apply (eq_div_iff hn').mpr
      linarith only [rel]
    have q1 : q 1 = 0 := by
      simpa [q2] using rel
    fin_cases i <;> assumption
  have lt01 : log π < π := by linarith [log_lt_sub_one_of_pos pi_pos hp.ne']
  have lt12 : π < π ^ π := self_lt_rpow_of_one_lt hp hp
  have binj : Function.Injective b := by
    intro i j hij
    have h := congrArg Complex.re hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [b] at h; linarith only [h, lt01, lt12])
  have bsub : Set.range b ⊆ Set.range z ∪ Set.range (Complex.exp ∘ z) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, he1⟩
    · exact Or.inr ⟨2, he2⟩
  let K := adjoin (algebraicClosure ℚ ℂ) (Set.range b)
  have bm (i : Fin 3) : b i ∈ K := subset_adjoin _ _ ⟨i, rfl⟩
  have hmI : Complex.I ∈ K :=
    K.algebraMap_mem ⟨Complex.I, mem_algebraicClosure_iff'.mpr Complex.isIntegral_rat_I⟩
  have zsub : Set.range z ∪ Set.range (Complex.exp ∘ z) ⊆ K := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact K.mul_mem (bm 1) hmI
      · exact bm 0
      · change ((log π * π : ℝ) : ℂ) ∈ K
        rw [Complex.ofReal_mul]
        exact K.mul_mem (bm 0) (bm 1)
    · change Complex.exp (z i) ∈ K
      fin_cases i
      · change Complex.exp (z 0) ∈ K
        rw [he0]
        exact K.neg_mem K.one_mem
      · change Complex.exp (z 1) ∈ K
        rw [he1]
        exact bm 1
      · change Complex.exp (z 2) ∈ K
        rw [he2]
        exact bm 2
  have ind := hSSC 3 z b lin binj bsub zsub
  intro halg
  exact ind.transcendental 2 (IsAlgebraic.algebraMap (A := ℂ) halg)
