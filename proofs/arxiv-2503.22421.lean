import OMAStatements.S_arxiv_2503_22421

/-!
# arXiv 2503.22421: Irreducibility of x^n + (1 - x)^n + (±1/2)^n over ℚ

We prove Theorem 4.3 of Hayk Karapetyan (arXiv:2503.22421): for every `n ≥ 2`,
both `K (1 / 2) n` and `K (-1 / 2) n` are irreducible in `ℚ[X]`, where
`K a n = X ^ n + (1 - X) ^ n + C (a ^ n)`.

Proof outline:
1. Unify `a = ±1/2` via `ε ∈ {1, -1}` and `F ε n = (1 + X)^n + (1 - X)^n + C (ε^n) ∈ ℤ[X]`.
2. Apply the linear substitution `X ↦ 2 * X - 1` in `ℚ[X]` to relate `K (ε / 2) n` to `F ε n`.
3. Compute the exact coefficients of `F ε n`: constant term `2 + ε^n` is odd, all higher
   coefficients are even, and the leading coefficient (`2` for even `n`, `2n` for odd `n`)
   is not divisible by `4`.
4. Pass to the primitive part of the reversed polynomial `(F ε n).reverse`, apply Eisenstein's
   criterion at the prime ideal `Ideal.span {2}` in `ℤ`, lift to `ℚ[X]` via Gauss's lemma,
   and reverse back.
-/

namespace OMA.S_arxiv_2503_22421

open Polynomial

private noncomputable def F (ε : ℤ) (n : ℕ) : ℤ[X] :=
  (1 + X) ^ n + (1 - X) ^ n + C (ε ^ n)

private lemma coeff_one_add_X_pow (n k : ℕ) :
    ((1 + X : ℤ[X]) ^ n).coeff k = (n.choose k : ℤ) := by
  rw [add_comm (1 : ℤ[X]) X, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  have hterm : ∀ m : ℕ, (X ^ m * (n.choose m : ℤ[X])).coeff k =
      if m = k then (n.choose k : ℤ) else 0 := by
    intro m
    rw [show (n.choose m : ℤ[X]) = C (n.choose m : ℤ) by simp, mul_comm, coeff_C_mul_X_pow]
    by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  by_cases hk : k < n + 1
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : ℤ[X]) ^ n).coeff k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  rw [show (1 - X : ℤ[X]) = (-X) + 1 by ring, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  have hterm : ∀ m : ℕ, ((-X) ^ m * (n.choose m : ℤ[X])).coeff k =
      if m = k then (-1 : ℤ) ^ k * (n.choose k : ℤ) else 0 := by
    intro m
    have hpow : (-X : ℤ[X]) ^ m = C ((-1 : ℤ) ^ m) * X ^ m := by
      rw [show (-X : ℤ[X]) = C (-1 : ℤ) * X by simp, mul_pow, ← C_pow]
    rw [hpow, show (n.choose m : ℤ[X]) = C (n.choose m : ℤ) by simp,
      mul_right_comm, ← C_mul, coeff_C_mul_X_pow]
    by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  by_cases hk : k < n + 1
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma coeff_F_zero (ε : ℤ) (n : ℕ) :
    (F ε n).coeff 0 = 2 + ε ^ n := by
  simp only [F, coeff_add, coeff_one_add_X_pow, coeff_one_sub_X_pow, coeff_C_zero,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
  ring

private lemma coeff_F_pos (ε : ℤ) (n k : ℕ) (hk : 1 ≤ k) :
    (F ε n).coeff k = (1 + (-1 : ℤ) ^ k) * (n.choose k : ℤ) := by
  simp only [F, coeff_add, coeff_one_add_X_pow, coeff_one_sub_X_pow,
    coeff_C, show k ≠ 0 by omega, ↓reduceIte, add_zero]
  ring

private lemma F_coeff_zero_not_dvd_two (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    ¬ (2 : ℤ) ∣ (F ε n).coeff 0 := by
  rw [coeff_F_zero]
  rcases hε with rfl | rfl
  · simp only [one_pow]; omega
  · rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow]; omega
    · rw [hn.neg_one_pow]; omega

private lemma F_coeff_zero_ne_zero (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    (F ε n).coeff 0 ≠ 0 := by
  intro h
  exact F_coeff_zero_not_dvd_two ε hε n (h ▸ dvd_zero 2)

private lemma two_dvd_F_coeff_pos (ε : ℤ) (n k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ∣ (F ε n).coeff k := by
  rw [coeff_F_pos ε n k hk]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [hk_even.neg_one_pow]
    exact ⟨(n.choose k : ℤ), by ring⟩
  · rw [hk_odd.neg_one_pow]
    simp

private lemma F_natDegree_and_leadingCoeff (ε : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (F ε n).natDegree ∧ ¬ (4 : ℤ) ∣ (F ε n).leadingCoeff := by
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hdeg : (F ε n).natDegree = n := by
      apply le_antisymm
      · refine natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
        rw [coeff_F_pos ε n k (by omega), Nat.choose_eq_zero_of_lt hk]
        simp
      · refine le_natDegree_of_ne_zero ?_
        rw [coeff_F_pos ε n n (by omega), hn_even.neg_one_pow, Nat.choose_self]
        norm_num
    refine ⟨by omega, ?_⟩
    rw [leadingCoeff, hdeg, coeff_F_pos ε n n (by omega), hn_even.neg_one_pow, Nat.choose_self]
    norm_num
  · have heven : Even (n - 1) := by
      rcases hn_odd with ⟨m, rfl⟩
      exact ⟨m, by omega⟩
    have hch : n.choose (n - 1) = n := by
      rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
    have hdeg : (F ε n).natDegree = n - 1 := by
      apply le_antisymm
      · refine natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
        rw [coeff_F_pos ε n k (by omega)]
        by_cases hkn : k = n
        · subst hkn; rw [hn_odd.neg_one_pow]; simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]; simp
      · refine le_natDegree_of_ne_zero ?_
        rw [coeff_F_pos ε n (n - 1) (by omega), heven.neg_one_pow, hch]
        omega
    refine ⟨by omega, ?_⟩
    rw [leadingCoeff, hdeg, coeff_F_pos ε n (n - 1) (by omega), heven.neg_one_pow, hch]
    rcases hn_odd with ⟨m, rfl⟩
    intro ⟨q, hq⟩
    omega

private lemma reverse_natDegree_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : R[X]}
    (hf0 : f.coeff 0 ≠ 0) : f.reverse.natDegree = f.natDegree := by
  have htr : f.natTrailingDegree = 0 :=
    le_antisymm (natTrailingDegree_le_of_ne_zero hf0) (Nat.zero_le _)
  rw [reverse_natDegree, htr, Nat.sub_zero]

private lemma irreducible_primPart_reverse_F (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (n : ℕ) (hn : 2 ≤ n) :
    Irreducible (F ε n).reverse.primPart := by
  let G : ℤ[X] := (F ε n).reverse
  let P : ℤ[X] := G.primPart
  let c : ℤ := G.content
  have hF0 : (F ε n).coeff 0 ≠ 0 := F_coeff_zero_ne_zero ε hε n
  have hG_deg : G.natDegree = (F ε n).natDegree := reverse_natDegree_of_coeff_zero_ne_zero hF0
  have hG_eq : G = C c * P := G.eq_C_content_mul_primPart
  have hP_deg : P.natDegree = (F ε n).natDegree := by
    rw [natDegree_primPart, hG_deg]
  have hcoeff : ∀ k, G.coeff k = c * P.coeff k := fun k => by
    conv_lhs => rw [hG_eq]
    rw [coeff_C_mul]
  have hG_lead : G.leadingCoeff = (F ε n).coeff 0 := by
    rw [leadingCoeff, hG_deg]
    change (F ε n).reverse.coeff (F ε n).natDegree = (F ε n).coeff 0
    rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
  have hlead_eq : G.leadingCoeff = c * P.leadingCoeff := by
    rw [leadingCoeff, leadingCoeff, hG_deg, ← hP_deg, hcoeff]
  have hnot2_Glead : ¬ (2 : ℤ) ∣ G.leadingCoeff := by
    rw [hG_lead]; exact F_coeff_zero_not_dvd_two ε hε n
  have hnot2_c : ¬ (2 : ℤ) ∣ c := fun h =>
    hnot2_Glead (hlead_eq ▸ dvd_mul_of_dvd_left h _)
  have hnot2_Plead : ¬ (2 : ℤ) ∣ P.leadingCoeff := fun h =>
    hnot2_Glead (hlead_eq ▸ dvd_mul_of_dvd_right h _)
  have ⟨hF_deg_pos, hnot4_Flead⟩ := F_natDegree_and_leadingCoeff ε n hn
  have hG_coeff0 : G.coeff 0 = (F ε n).leadingCoeff := by
    change (F ε n).reverse.coeff 0 = (F ε n).leadingCoeff
    rw [coeff_reverse, revAt_zero, leadingCoeff]
  have hnot4_P0 : ¬ (4 : ℤ) ∣ P.coeff 0 := fun h =>
    hnot4_Flead (hG_coeff0 ▸ (hcoeff 0) ▸ dvd_mul_of_dvd_right h _)
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  have heis : P.IsEisensteinAt (Ideal.span {(2 : ℤ)}) :=
    { leading := by
        rw [Ideal.mem_span_singleton]
        exact hnot2_Plead
      mem := fun {k} hk => by
        rw [Ideal.mem_span_singleton]
        have hk' : k < (F ε n).natDegree := hP_deg ▸ hk
        have h2G : (2 : ℤ) ∣ G.coeff k := by
          change (2 : ℤ) ∣ (F ε n).reverse.coeff k
          rw [coeff_reverse, revAt_le (by omega)]
          exact two_dvd_F_coeff_pos ε n ((F ε n).natDegree - k) (by omega)
        rw [hcoeff k] at h2G
        exact (Int.prime_two.dvd_or_dvd h2G).resolve_left hnot2_c
      notMem := by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        simpa using hnot4_P0 }
  exact heis.irreducible hp (isPrimitive_primPart G) (by omega)

private lemma irreducible_of_irreducible_reverse {f : ℚ[X]} (hf0 : f.coeff 0 ≠ 0)
    (hrev : Irreducible f.reverse) : Irreducible f := by
  have hunit_iff : ∀ p : ℚ[X], p ≠ 0 → (IsUnit p ↔ p.natDegree = 0) := by
    intro p hp
    constructor
    · exact fun h => natDegree_eq_zero_of_isUnit h
    · intro hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg]
      have hp0 : p.coeff 0 ≠ 0 := by
        intro h0
        apply hp
        rw [eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp0)
  refine ⟨?_, ?_⟩
  · intro huf
    have hdeg0 : f.natDegree = 0 := natDegree_eq_zero_of_isUnit huf
    have hrev_deg : f.reverse.natDegree = 0 := by
      rw [reverse_natDegree_of_coeff_zero_ne_zero hf0, hdeg0]
    exact hrev.not_isUnit ((hunit_iff f.reverse hrev.ne_zero).mpr hrev_deg)
  · intro a b hab
    have hab0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab]; exact hf0
    have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hab0
    have ha_ne : a ≠ 0 := fun h => ha0 (by simp [h])
    have hb_ne : b ≠ 0 := fun h => hb0 (by simp [h])
    have hrev_eq : f.reverse = a.reverse * b.reverse := by
      rw [hab, reverse_mul (mul_ne_zero (leadingCoeff_ne_zero.mpr ha_ne)
        (leadingCoeff_ne_zero.mpr hb_ne))]
    rcases hrev.isUnit_or_isUnit hrev_eq with hua | hub
    · left
      have hdeg := natDegree_eq_zero_of_isUnit hua
      rw [reverse_natDegree_of_coeff_zero_ne_zero ha0] at hdeg
      exact (hunit_iff a ha_ne).mpr hdeg
    · right
      have hdeg := natDegree_eq_zero_of_isUnit hub
      rw [reverse_natDegree_of_coeff_zero_ne_zero hb0] at hdeg
      exact (hunit_iff b hb_ne).mpr hdeg

private lemma irreducible_map_F (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : ℕ) (hn : 2 ≤ n) :
    Irreducible ((F ε n).map (algebraMap ℤ ℚ)) := by
  let G : ℤ[X] := (F ε n).reverse
  have hP_irr : Irreducible G.primPart := irreducible_primPart_reverse_F ε hε n hn
  have hP_map_irr : Irreducible (G.primPart.map (algebraMap ℤ ℚ)) :=
    (isPrimitive_primPart G).irreducible_iff_irreducible_map_fraction_map.mp hP_irr
  have hF0 : (F ε n).coeff 0 ≠ 0 := F_coeff_zero_ne_zero ε hε n
  have hG_ne : G ≠ 0 := by
    intro h
    have hlead : G.coeff (F ε n).natDegree = (F ε n).coeff 0 := by
      change (F ε n).reverse.coeff (F ε n).natDegree = (F ε n).coeff 0
      rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
    rw [h, coeff_zero] at hlead
    exact hF0 hlead.symm
  have hc_ne : G.content ≠ 0 := by
    intro hc0
    apply hG_ne
    rw [G.eq_C_content_mul_primPart, hc0, map_zero, zero_mul]
  have hG_map_irr : Irreducible (G.map (algebraMap ℤ ℚ)) := by
    have hEq : G.map (algebraMap ℤ ℚ) =
        C (algebraMap ℤ ℚ G.content) * G.primPart.map (algebraMap ℤ ℚ) := by
      conv_lhs => rw [G.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, map_C]
    rw [hEq]
    have hunit : IsUnit (C (algebraMap ℤ ℚ G.content)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hc_ne))
    exact (associated_unit_mul_left (G.primPart.map (algebraMap ℤ ℚ))
      (C (algebraMap ℤ ℚ G.content)) hunit).symm.irreducible hP_map_irr
  have hrev_eq : ((F ε n).map (algebraMap ℤ ℚ)).reverse = G.map (algebraMap ℤ ℚ) := by
    have hdeg_map : ((F ε n).map (algebraMap ℤ ℚ)).natDegree = (F ε n).natDegree :=
      natDegree_map_eq_of_injective Int.cast_injective _
    ext k
    rw [coeff_reverse, coeff_map, hdeg_map, coeff_map]
    change (algebraMap ℤ ℚ) ((F ε n).coeff (revAt (F ε n).natDegree k)) =
      (algebraMap ℤ ℚ) ((F ε n).reverse.coeff k)
    rw [coeff_reverse]
  refine irreducible_of_irreducible_reverse ?_ (hrev_eq ▸ hG_map_irr)
  rw [coeff_map]
  simpa using hF0

private lemma irreducible_K_half (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : ℕ) (hn : 2 ≤ n) :
    Irreducible (K ((ε : ℚ) / 2) n) := by
  let f : ℚ[X] →+* ℚ[X] := (aeval (2 * X - 1 : ℚ[X])).toRingHom
  let g : ℚ[X] →+* ℚ[X] := (aeval (C (1 / 2 : ℚ) * (X + 1) : ℚ[X])).toRingHom
  have hfg : f.comp g = RingHom.id ℚ[X] := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [f, g, RingHom.comp_apply, algebraMap_eq]
    · simp only [RingHom.comp_apply, RingHom.id_apply, f, g, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, map_mul, map_add, map_one, aeval_C, algebraMap_eq]
      have h2 : (C (1 / 2 : ℚ) : ℚ[X]) * (2 * X) = X := by
        rw [show (2 : ℚ[X]) = C (2 : ℚ) by rw [map_ofNat], ← mul_assoc, ← C_mul]
        norm_num
      calc C (1 / 2 : ℚ) * (2 * X - 1 + 1) = C (1 / 2 : ℚ) * (2 * X) := by ring
        _ = X := h2
  have hgf : g.comp f = RingHom.id ℚ[X] := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [f, g, RingHom.comp_apply, algebraMap_eq]
    · simp only [RingHom.comp_apply, RingHom.id_apply, f, g, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X, map_sub, map_mul, map_ofNat, map_one]
      have h2 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
        rw [show (2 : ℚ[X]) = C (2 : ℚ) by rw [map_ofNat], ← C_mul]
        norm_num
      calc 2 * (C (1 / 2 : ℚ) * (X + 1)) - 1 = (2 * C (1 / 2 : ℚ)) * (X + 1) - 1 := by ring
        _ = 1 * (X + 1) - 1 := by rw [h2]
        _ = X := by ring
  let e : ℚ[X] ≃+* ℚ[X] :=
    { toFun := f
      invFun := g
      left_inv := fun p => congr_arg (fun h => h p) hgf
      right_inv := fun p => congr_arg (fun h => h p) hfg
      map_mul' := f.map_mul
      map_add' := f.map_add }
  have hF_irr : Irreducible (e ((F ε n).map (algebraMap ℤ ℚ))) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mpr (irreducible_map_F ε hε n hn)
  have he_eq : e ((F ε n).map (algebraMap ℤ ℚ)) = C ((2 : ℚ) ^ n) * K ((ε : ℚ) / 2) n := by
    change f ((F ε n).map (algebraMap ℤ ℚ)) = C ((2 : ℚ) ^ n) * K ((ε : ℚ) / 2) n
    simp only [F, K, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, map_C, map_pow,
      f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_one,
      aeval_X, aeval_C, algebraMap_eq]
    have h1 : (1 + (2 * X - 1) : ℚ[X]) ^ n = C (2 : ℚ) ^ n * X ^ n := by
      rw [show (1 + (2 * X - 1) : ℚ[X]) = C (2 : ℚ) * X by rw [map_ofNat]; ring, mul_pow]
    have h2 : (1 - (2 * X - 1) : ℚ[X]) ^ n = C (2 : ℚ) ^ n * (1 - X) ^ n := by
      rw [show (1 - (2 * X - 1) : ℚ[X]) = C (2 : ℚ) * (1 - X) by rw [map_ofNat]; ring, mul_pow]
    have h3 : C ((algebraMap ℤ ℚ) ε) ^ n = C (2 : ℚ) ^ n * C ((ε : ℚ) / 2) ^ n := by
      rw [← mul_pow, ← C_mul]
      congr 1
      simp [mul_div_cancel₀]
    rw [h1, h2, h3]
    ring
  rw [he_eq] at hF_irr
  have hunit : IsUnit (C ((2 : ℚ) ^ n)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity))
  exact (associated_unit_mul_left (K ((ε : ℚ) / 2) n) (C ((2 : ℚ) ^ n)) hunit).irreducible hF_irr

end OMA.S_arxiv_2503_22421

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_22421.main := by
  intro n hn
  constructor
  · simpa using OMA.S_arxiv_2503_22421.irreducible_K_half 1 (Or.inl rfl) n hn
  · simpa using OMA.S_arxiv_2503_22421.irreducible_K_half (-1) (Or.inr rfl) n hn
