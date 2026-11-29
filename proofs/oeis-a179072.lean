import OMAStatements.S_oeis_a179072

open scoped BigOperators
open Polynomial Finset

namespace Chapman179072

private theorem eval_prod_roots {ι : Type*} (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∏ a ∈ s, (X - C (f a))).eval z = ∏ a ∈ s, (z - f a) := by
  simp [Polynomial.eval_prod]

private theorem natDegree_prod_roots {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ a ∈ s, (X - C (f a))).natDegree = s.card := by
  rw [natDegree_prod_of_monic s _ (fun a _ => monic_X_sub_C (f a))]
  simp

private theorem char_prod {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (s : Finset (ZMod p)) :
    ∏ a ∈ s, ψ a = ψ (∑ a ∈ s, a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]

private theorem eval_coeffs (P : ℂ[X]) {k : ℕ} (h : P.natDegree ≤ k) (z : ℂ) :
    P.eval z = P.coeff 0 + ∑ j : Fin k, P.coeff (j.val + 1) * z ^ (j.val + 1) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < k + 1 by omega)]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff (j + 1) * z ^ (j + 1))]
  simp [add_comm]

/-- The difference of the residue and nonresidue root polynomials supplies a
kernel vector via additive-character orthogonality. -/
private theorem result (p : ℕ) [Fact p.Prime] (hp : 3 < p) (hp4 : p % 4 = 3) :
    (OMA.S_oeis_a179072.chapmanMatrix p).det = 0 := by
  classical
  let k := (p - 1) / 2
  have hk : 2 * k + 1 = p := by dsimp [k]; omega
  have hkodd : Odd k := by refine ⟨p / 4, ?_⟩; dsimp [k]; omega
  let F := ZMod p
  let χ := quadraticChar F
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hχneg : χ (-1) = -1 := by
    exact quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  have hneg (a : F) : χ (-a) = -χ a := by
    rw [neg_eq_neg_one_mul, map_mul, hχneg, neg_one_mul]
  let S := (univ : Finset F).filter fun a => χ a = 1
  let T := (univ : Finset F).filter fun a => χ a = -1
  have hS (a : F) : a ∈ S ↔ χ a = 1 := by simp [S]
  have hT (a : F) : a ∈ T ↔ χ a = -1 := by simp [T]
  have hST (a : F) : -a ∈ T ↔ a ∈ S := by rw [hT, hS, hneg, neg_inj]
  have hTmap : S.map (Equiv.neg F).toEmbedding = T := by
    ext a
    simp only [mem_map, Equiv.toEmbedding_apply, Equiv.neg_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hST b).mpr hb
    · intro ha
      exact ⟨-a, (hST (-a)).mp (by rwa [neg_neg]), neg_neg a⟩
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have e := (hS a).mp ha
    rw [(hT a).mp hb] at e
    norm_num at e
  have hcover : S ∪ T = univ.erase (0 : F) := by
    ext a
    simp only [mem_union, hS, hT, mem_erase, mem_univ, and_true]
    constructor
    · intro h e
      subst a
      simp [χ] at h
    · exact quadraticChar_dichotomy
  have hcard : S.card = k := by
    have h := card_union_of_disjoint hdis
    rw [hcover, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      ← hTmap, card_map] at h
    omega
  have hcardT : T.card = k := by rw [← hTmap, card_map, hcard]
  -- Multiplication by the nonidentity square 4 permutes the residues.
  have hsumS : ∑ a ∈ S, a = 0 := by
    have h2 : (2 : F) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h4 : (4 : F) ≠ 1 := by
      intro h
      have h3 : (3 : F) = 0 := by linear_combination h
      change ((3 : ℕ) : ZMod p) = 0 at h3
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    have hχ4 : χ (4 : F) = 1 := by
      rw [show (4 : F) = 2 ^ 2 by ring, map_pow]
      exact quadraticChar_sq_one h2
    have h4nz : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero _ h2
    let e := Equiv.mulLeft₀ (4 : F) h4nz
    have he : S.map e.toEmbedding = S := by
      ext a
      rw [Finset.mem_map]
      have he' (b : F) : e b ∈ S ↔ b ∈ S := by
        rw [hS, hS]
        change χ (4 * b) = 1 ↔ χ b = 1
        rw [map_mul, hχ4, one_mul]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact (he' b).mpr hb
      · intro ha
        exact ⟨e.symm a, (he' _).mp (by simpa using ha), e.apply_symm_apply a⟩
    have heq : (4 : F) * (∑ a ∈ S, a) = ∑ a ∈ S, a := by
      rw [mul_sum]
      calc
        _ = ∑ a ∈ S.map e.toEmbedding, a := by rw [sum_map]; rfl
        _ = _ := by rw [he]
    exact (mul_eq_zero.mp (show ((4 : F) - 1) * (∑ a ∈ S, a) = 0 by
      rw [sub_mul, one_mul, heq, sub_self])).resolve_left (sub_ne_zero.mpr h4)
  have hsumT : ∑ a ∈ T, a = 0 := by
    rw [← hTmap, sum_map]
    change ∑ a ∈ S, -a = 0
    rw [sum_neg_distrib, hsumS, neg_zero]
  let P : ℂ[X] := ∏ a ∈ S, (X - C (ψ a))
  let Q : ℂ[X] := ∏ a ∈ T, (X - C (ψ a))
  have hPdeg : P.natDegree = k := (natDegree_prod_roots S ψ).trans hcard
  have hQdeg : Q.natDegree = k := (natDegree_prod_roots T ψ).trans hcardT
  have hP0 : P.eval 0 = -1 := by
    rw [eval_prod_roots]
    simp only [zero_sub, ← neg_one_mul (ψ _), prod_mul_distrib, prod_const,
      hcard, hkodd.neg_one_pow]
    rw [char_prod ψ S, hsumS, AddChar.map_zero_eq_one, mul_one]
  have hQ0 : Q.eval 0 = -1 := by
    rw [eval_prod_roots]
    simp only [zero_sub, ← neg_one_mul (ψ _), prod_mul_distrib, prod_const,
      hcardT, hkodd.neg_one_pow]
    rw [char_prod ψ T, hsumT, AddChar.map_zero_eq_one, mul_one]
  -- The two sets of roots are inverse to each other under the additive character.
  have h1 : Q.eval 1 = -P.eval 1 := by
    rw [eval_prod_roots, eval_prod_roots, ← hTmap, prod_map]
    have he (a : F) : 1 - ψ (-a) = (-ψ (-a)) * (1 - ψ a) := by
      have he' : ψ (-a) * ψ a = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel]; simp
      linear_combination -he'
    simp only [Equiv.toEmbedding_apply, Equiv.neg_apply, he, prod_mul_distrib]
    have he' : (∏ a ∈ S, -ψ (-a)) = -1 := by
      simp only [← neg_one_mul (ψ _), prod_mul_distrib, prod_const, hcard, hkodd.neg_one_pow]
      rw [show (∏ a ∈ S, ψ (-a)) = ∏ a ∈ T, ψ a by rw [← hTmap, prod_map]; rfl,
        char_prod ψ T, hsumT, AddChar.map_zero_eq_one, mul_one]
    rw [he', neg_one_mul]
  have hroots (a : F) : χ a = 1 → P.eval (ψ a) = 0 := by
    intro ha
    rw [eval_prod_roots]
    exact prod_eq_zero ((hS a).mpr ha) (sub_self _)
  have hrootT (a : F) : χ a = -1 → Q.eval (ψ a) = 0 := by
    intro ha
    rw [eval_prod_roots]
    exact prod_eq_zero ((hT a).mpr ha) (sub_self _)
  have hne : P.eval (ψ 1) ≠ Q.eval (ψ 1) := by
    rw [hroots 1 (map_one χ), eval_prod_roots]
    symm
    refine prod_ne_zero_iff.mpr fun a ha e => ?_
    have eq : ψ (1 - a) = 1 := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, sub_eq_zero.mp e,
        ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have ea : a = 1 := by
      symm
      exact sub_eq_zero.mp ((AddChar.IsPrimitive.zmod_char_eq_one_iff p hψ (1 - a)).mp eq)
    subst a
    have ht := (hT 1).mp ha
    rw [map_one] at ht
    norm_num at ht
  -- Multiplication by the quadratic character exchanges these evaluations.
  let U := P - Q
  let V := -(P + Q)
  have hu0 : U.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    change (P - Q).eval 0 = 0
    rw [eval_sub, hP0, hQ0, sub_self]
  have hv (a : F) : (χ a : ℂ) * U.eval (ψ a) = V.eval (ψ a) := by
    change (χ a : ℂ) * (P - Q).eval (ψ a) = (-(P + Q)).eval (ψ a)
    rw [eval_sub, eval_neg, eval_add]
    by_cases ha : a = 0
    · subst a
      simp [χ, h1]
    · rcases (quadraticChar_dichotomy ha : χ a = 1 ∨ χ a = -1) with h | h
      · rw [show χ a = 1 from h, hroots a h]; simp
      · rw [show χ a = -1 from h, hrootT a h]; simp
  have hu : U.natDegree ≤ k := (natDegree_sub_le _ _).trans (by rw [hPdeg, hQdeg, max_self])
  have hvdeg : V.natDegree ≤ k := by
    change (-(P + Q)).natDegree ≤ k
    rw [natDegree_neg]
    exact (natDegree_add_le _ _).trans (by rw [hPdeg, hQdeg, max_self])
  let v : Fin k → ℂ := fun j => U.coeff (j.val + 1)
  have hvnz : v ≠ 0 := by
    intro h
    apply hne
    have e := eval_coeffs U hu (ψ 1)
    change U.eval (ψ 1) = U.coeff 0 + ∑ j : Fin k, v j * ψ 1 ^ (j.val + 1) at e
    rw [h, hu0] at e
    simpa [U, sub_eq_zero] using e
  let χC := χ.ringHomComp (Int.castRingHom ℂ)
  have hc (a : F) : χC a = (χ a : ℂ) := rfl
  have hχC : χC ≠ 1 := by
    intro h
    have e := DFunLike.congr_fun h (-1 : F)
    rw [hc, hχneg] at e
    have e' : (1 : MulChar F ℂ) (-1 : F) = 1 := by
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (by simp))
    rw [e'] at e
    norm_num at e
  let G := gaussSum χC ψ
  have hG : G ≠ 0 := gaussSum_ne_zero_of_nontrivial
    (by change (Fintype.card (ZMod p) : ℂ) ≠ 0; rw [ZMod.card]; exact_mod_cast (show p ≠ 0 by omega))
    hχC hψ
  have gauss (b : F) (hb : b ≠ 0) :
      ∑ a : F, (χ a : ℂ) * ψ (a * b) = G * (χ b : ℂ) := by
    let u : Fˣ := Units.mk0 b hb
    have e := gaussSum_mulShift χC ψ u
    change χC b * gaussSum χC (ψ.mulShift b) = G at e
    simp only [gaussSum, AddChar.mulShift_apply, hc, mul_comm b] at e
    rcases (quadraticChar_dichotomy hb : χ b = 1 ∨ χ b = -1) with h | h
    · rw [show χ b = 1 from h] at e ⊢
      simpa using e
    · rw [show χ b = -1 from h] at e ⊢
      push_cast at e ⊢
      linear_combination -e
  have pow_eval (a : F) (j : ℕ) : ψ a ^ j = ψ (a * (j : F)) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  have ortho (m : ℕ) (hm0 : 0 < m) (hm : m < p) : ∑ a : F, ψ (a * (m : F)) = 0 := by
    have hn : (m : F) ≠ 0 := by
      change (m : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hm0 hm
    rw [AddChar.sum_mulShift _ hψ, if_neg hn, Nat.cast_zero]
  let M := (OMA.S_oeis_a179072.chapmanMatrix p).map (Int.castRingHom ℂ)
  have hM : M.mulVec v = 0 := by
    funext i
    change ∑ j : Fin k, M i j * v j = 0
    have hb (j : Fin k) : i.val + 1 + (j.val + 1) < p := by
      have := i.isLt
      have := j.isLt
      omega
    have hentry (j : Fin k) :
        M i j = (χ ((i.val + 1 + (j.val + 1) : ℕ) : F) : ℂ) := by
      change (legendreSym p (↑(i.val + 1 + (j.val + 1)) : ℤ) : ℂ) = _
      simp only [legendreSym, Int.cast_natCast]
      rfl
    have join (a : F) (m n : ℕ) :
        ψ (a * (m : F)) * ψ (a * (n : F)) = ψ (a * ((m + n : ℕ) : F)) := by
      rw [← AddChar.map_add_eq_mul, Nat.cast_add, mul_add]
    -- Every frequency here lies strictly between 0 and p.
    have sumV : ∑ a : F, ψ (a * ((i.val + 1 : ℕ) : F)) * V.eval (ψ a) = 0 := by
      simp_rw [eval_coeffs V hvdeg, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [← Finset.sum_mul, ortho _ (by omega) (by have := i.isLt; omega), zero_mul, zero_add,
        Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      calc
        _ = ∑ a : F, V.coeff (j.val + 1) *
            ψ (a * ((i.val + 1 + (j.val + 1) : ℕ) : F)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [pow_eval, mul_left_comm, join]
        _ = 0 := by rw [← Finset.mul_sum, ortho _ (by omega) (hb j), mul_zero]
    apply (mul_eq_zero.mp ?_).resolve_left hG
    calc
      G * (∑ j : Fin k, M i j * v j) =
          ∑ j : Fin k, (∑ a : F, (χ a : ℂ) *
            ψ (a * ((i.val + 1 + (j.val + 1) : ℕ) : F))) * v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, hentry, gauss _]
        change ((i.val + 1 + (j.val + 1) : ℕ) : ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (hb j)
      _ = ∑ a : F, ψ (a * ((i.val + 1 : ℕ) : F)) * V.eval (ψ a) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [← hv, eval_coeffs U hu, hu0, zero_add, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_eval, ← join]
        dsimp only [v]
        ring
      _ = 0 := sumV
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvnz, hM⟩
  change ((Int.castRingHom ℂ).mapMatrix (OMA.S_oeis_a179072.chapmanMatrix p)).det = 0 at hdet
  rw [← RingHom.map_det] at hdet
  change ((OMA.S_oeis_a179072.chapmanMatrix p).det : ℂ) = 0 at hdet
  exact_mod_cast hdet

end Chapman179072

theorem OMA.solution : type_of% @OMA.S_oeis_a179072.main := Chapman179072.result
