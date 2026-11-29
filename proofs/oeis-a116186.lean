import OMAStatements.S_oeis_a116186
import Mathlib

lemma key (n : ℕ) (g : Fin n → ℂ) (s : Finset ℂ)
    (hs : AlgebraicIndependent ℚ (fun x : s => (x : ℂ)))
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin ℚ (Set.range g)) x) : s.card ≤ n := by
  let A := Algebra.adjoin ℚ (Set.range g)
  let B := Subalgebra.algebraicClosure A ℂ
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2
    fun x y e => Subtype.ext (congrArg Subtype.val e :)
  have h0 : Algebra.trdeg A B = 0 := by
    refine nonpos_iff_eq_zero.1 (ciSup_le' fun t => ?_)
    rw [nonpos_iff_eq_zero, Cardinal.mk_eq_zero_iff]
    exact ⟨fun x => AlgebraicIndependent.transcendental t.2 x
      ((isAlgebraic_algHom_iff B.val Subtype.val_injective).1 x.1.2)⟩
  have h1 : Algebra.trdeg ℚ A ≤ n := by
    show Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range g)) ≤ n
    rw [Algebra.adjoin_range_eq_range_aeval]
    open Algebra in
    refine (trdeg_le_of_surjective (MvPolynomial.aeval g).rangeRestrict
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  have h2 : AlgebraicIndependent ℚ (fun x : s => (⟨x, h x x.2⟩ : B)) :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars ℚ) hs
  have h3 := h2.cardinalMk_le_trdeg
  have h4 : Algebra.trdeg ℚ A + Algebra.trdeg A B = Algebra.trdeg ℚ B := by
    open Algebra in exact trdeg_add_eq (R := ℚ) (S := A) (A := B)
  rw [← h4, h0, add_zero] at h3
  have h5 := h3.trans h1
  simpa using h5

lemma gen {n : ℕ} (g : Fin n → ℂ) (i : Fin n) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range g)) (g i) :=
  isAlgebraic_algebraMap
    (⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range g))

lemma up {n : ℕ} (g : Fin n → ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range g)) x := by
  obtain ⟨q, hq, e⟩ := hx
  refine ⟨q.map (algebraMap ℚ (Algebra.adjoin ℚ (Set.range g))),
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hq, ?_⟩
  rwa [Polynomial.aeval_map_algebraMap]

theorem OMA.solution : type_of% @OMA.S_oeis_a116186.main := by
  intro hS hα
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Complex.exp (-((Real.pi : ℂ) / 2)) = t :=
    ⟨Real.exp (-(Real.pi / 2)), by simp [Complex.ofReal_exp]⟩
  have hII : Complex.I ^ Complex.I = (t : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, mul_assoc,
      Complex.I_mul_I, mul_neg_one, ht]
  rw [hII, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I] at hα
  have hI : IsAlgebraic ℚ Complex.I :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, by simp⟩
  have hirr : ∀ r : ℚ, (t : ℂ) ≠ r := by
    intro r hr
    have li : LinearIndependent ℚ ![(Real.pi : ℂ), (Real.pi : ℂ) * Complex.I] := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      rw [Fin.sum_univ_two] at hc
      have h1 := congrArg Complex.re hc
      have h2 := congrArg Complex.im hc
      simp [Rat.smul_def, Real.pi_ne_zero] at h1 h2
      intro i
      fin_cases i <;> assumption
    obtain ⟨s, hs, hc, hi⟩ := hS 2 _ li
    have : s.card ≤ 1 := by
      refine key 1 ![(Real.pi : ℂ)] s hi (fun x hx => ?_)
      let B := Subalgebra.algebraicClosure
        (Algebra.adjoin ℚ (Set.range ![(Real.pi : ℂ)])) ℂ
      show x ∈ B
      have hp : (Real.pi : ℂ) ∈ B := gen ![(Real.pi : ℂ)] 0
      have hI' : Complex.I ∈ B := up ![(Real.pi : ℂ)] hI
      have he' : Complex.exp (Real.pi : ℂ) = algebraMap ℚ ℂ ((r ^ 2)⁻¹) := by
        rw [map_inv₀, map_pow, eq_ratCast, ← hr, ← ht, ← Complex.exp_nat_mul,
          ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      have he : Complex.exp (Real.pi : ℂ) ∈ B := by
        rw [he']
        exact up ![(Real.pi : ℂ)] (isAlgebraic_algebraMap _)
      have hm : Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ B := by
        rw [Complex.exp_pi_mul_I]
        exact neg_mem (one_mem _)
      rcases Finset.mem_union.1 (hs hx) with h | h <;>
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h <;> fin_cases i
      exacts [hp, mul_mem hp hI', he, hm]
    omega
  have li : LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, -((Real.pi : ℂ) / 2),
      (Real.pi : ℂ) / 2 * Complex.I * (t : ℂ)] := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [Fin.sum_univ_three] at hc
    have h1 := congrArg Complex.re hc
    have h2 := congrArg Complex.im hc
    simp [Rat.smul_def, Real.pi_ne_zero] at h1 h2
    have h2' : Real.pi * ((c 0 : ℝ) + (c 2 : ℝ) * t / 2) = 0 := by linear_combination h2
    have hc2 : c 2 = 0 := by
      by_contra h
      apply hirr (-2 * c 0 / c 2)
      have h6 : (c 2 : ℝ) ≠ 0 := by exact_mod_cast h
      have e : t = -2 * (c 0 : ℝ) / (c 2 : ℝ) := by
        rw [eq_div_iff h6]
        have := (mul_eq_zero.1 h2').resolve_left Real.pi_ne_zero
        linarith
      exact_mod_cast e
    have hc0 : c 0 = 0 := by simpa [hc2, Real.pi_ne_zero] using h2'
    intro i
    fin_cases i
    exacts [hc0, h1, hc2]
  obtain ⟨s, hs, hc, hi⟩ := hS 3 _ li
  have : s.card ≤ 2 := by
    refine key 2 ![(Real.pi : ℂ), (t : ℂ)] s hi (fun x hx => ?_)
    let B := Subalgebra.algebraicClosure
      (Algebra.adjoin ℚ (Set.range ![(Real.pi : ℂ), (t : ℂ)])) ℂ
    show x ∈ B
    have hp : (Real.pi : ℂ) ∈ B := gen ![(Real.pi : ℂ), (t : ℂ)] 0
    have ht' : (t : ℂ) ∈ B := gen ![(Real.pi : ℂ), (t : ℂ)] 1
    have hI' : Complex.I ∈ B := up ![(Real.pi : ℂ), (t : ℂ)] hI
    have h2 : (2 : ℂ)⁻¹ ∈ B := by
      have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 2⁻¹
      rw [map_inv₀, map_ofNat] at h
      exact up ![(Real.pi : ℂ), (t : ℂ)] h
    have hα' : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (t : ℂ)) ∈ B :=
      up ![(Real.pi : ℂ), (t : ℂ)] hα
    have hpd : (Real.pi : ℂ) / 2 ∈ B := by
      rw [div_eq_mul_inv]
      exact mul_mem hp h2
    have hm : Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ B := by
      rw [Complex.exp_pi_mul_I]
      exact neg_mem (one_mem _)
    have he : Complex.exp (-((Real.pi : ℂ) / 2)) ∈ B := by
      rw [ht]
      exact ht'
    rcases Finset.mem_union.1 (hs hx) with h | h <;>
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h <;> fin_cases i
    exacts [mul_mem hp hI', neg_mem hpd, mul_mem (mul_mem hpd hI') ht', hm, he, hα']
  omega
