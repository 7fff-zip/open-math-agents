import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2

-- Step CasasAlvero.casas_alvero_conjecture.R2.H1: hypothesis H1 of reduction
-- CasasAlvero.casas_alvero_conjecture.R2
-- Credit: @dogaozden

open Polynomial CasasAlvero

/-- A root of the `k`-th Hasse derivative is a root of the `k`-th iterated derivative. -/
lemma OMA.CAR2H1.root_iter {F : Type*} [Field F] (Q : F[X]) (k : ℕ) (a : F)
    (h : IsRoot (Q.hasseDeriv k) a) : (derivative^[k] Q).eval a = 0 := by
  rw [← factorial_smul_hasseDeriv]
  simp only [LinearMap.smul_apply, eval_smul, IsRoot.def] at h ⊢
  rw [h, smul_zero]

/-- Degrees at most three over any field of characteristic zero, with the root form of the
property. -/
lemma OMA.CAR2H1.small {F : Type*} [Field F] [CharZero F] (Q : F[X]) (hQ : Q.Monic)
    (hd : Q.natDegree ≤ 3) (hca : HasCasasAlveroPropᵣ Q) :
    ∃ α : F, Q = (X - C α) ^ Q.natDegree := by
  have hs := hQ.as_sum
  have hmem : ∀ i, i < Q.natDegree → i ∈ Finset.range Q.natDegree := fun i hi => Finset.mem_range.mpr hi
  rcases (by omega : Q.natDegree = 0 ∨ Q.natDegree = 1 ∨ Q.natDegree = 2 ∨ Q.natDegree = 3)
    with h | h | h | h <;> rw [h] at hs ⊢
  · refine ⟨0, ?_⟩
    simpa using hs
  · refine ⟨-Q.coeff 0, ?_⟩
    nth_rewrite 1 [hs]
    simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one, map_neg, sub_neg_eq_add]
  · obtain ⟨a, ha, ha'⟩ := hca 1 (hmem 1 (by omega))
    rw [hasseDeriv_one'] at ha'
    rw [hs] at ha ha'
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C, derivative_add,
      derivative_X_pow, derivative_mul, derivative_C, derivative_X, zero_mul] at ha ha'
    norm_num at ha ha'
    have hb : Q.coeff 1 = -2 * a := by linear_combination ha'
    have hc : Q.coeff 0 = a ^ 2 := by linear_combination ha - a * ha'
    refine ⟨a, ?_⟩
    nth_rewrite 1 [hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    rw [hb, hc]
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  · obtain ⟨a, ha, ha''⟩ := hca 2 (hmem 2 (by omega))
    obtain ⟨β, hβ, hβ'⟩ := hca 1 (hmem 1 (by omega))
    have ha2 := OMA.CAR2H1.root_iter Q 2 a ha''
    rw [hasseDeriv_one'] at hβ'
    rw [hs] at ha ha2 hβ hβ'
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C, derivative_add,
      derivative_X_pow, derivative_mul, derivative_C, derivative_X, zero_mul,
      derivative_natCast, derivative_ofNat, mul_zero] at ha ha2 hβ hβ'
    norm_num at ha ha2 hβ hβ'
    have hb : Q.coeff 2 = -3 * a := by linear_combination ha2 / 2
    have hd' : Q.coeff 0 = 2 * a ^ 3 - Q.coeff 1 * a := by linear_combination ha - a ^ 2 * hb
    have ht : -2 * (β - a) ^ 3 = 0 := by
      linear_combination hβ - (β - a) * hβ' - (-β ^ 2 + 2 * a * β) * hb - hd'
    have hβa : β - a = 0 := by
      have h2 : (-2 : F) ≠ 0 := by norm_num
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
        ((mul_eq_zero.mp ht).resolve_left h2)
    have hc : Q.coeff 1 = 3 * a ^ 2 := by
      have hβe : β = a := by linear_combination hβa
      rw [hβe] at hβ'
      linear_combination hβ' - 2 * a * hb
    refine ⟨a, ?_⟩
    nth_rewrite 1 [hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    rw [hd', hb, hc]
    simp only [map_mul, map_neg, map_pow, map_ofNat, map_sub]
    ring

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H1 := by
  intro K _ _ P hP hd hca
  let L := AlgebraicClosure K
  let f := algebraMap K L
  have hPm : (P.map f).Monic := hP.map f
  have hdeg : (P.map f).natDegree = P.natDegree := natDegree_map f
  have hcaL : HasCasasAlveroPropᵣ (P.map f) :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hca)
  obtain ⟨α, hα⟩ := OMA.CAR2H1.small (P.map f) hPm (by omega) hcaL
  rw [hdeg] at hα
  by_cases h0 : P.natDegree = 0
  · refine ⟨0, ?_⟩
    rw [h0, pow_zero]
    exact hP.natDegree_eq_zero.mp h0
  · set n := P.natDegree with hn
    let α' : K := -P.nextCoeff / n
    have hnc := congrArg nextCoeff hα
    rw [nextCoeff_map_eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C] at hnc
    have hnz : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hfn : f P.nextCoeff = -((n : L) * α) := by rw [hnc, nsmul_eq_mul, mul_neg]
    have hα' : f α' = α := by
      simp only [α', map_div₀, map_neg, map_natCast, hfn, neg_neg]
      rw [neg_neg]
      exact mul_div_cancel_left₀ α hnz
    refine ⟨α', ?_⟩
    apply map_injective f f.injective
    rw [hα, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hα']
