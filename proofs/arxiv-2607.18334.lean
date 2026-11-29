import OMAStatements.S_arxiv_2607_18334

/-!
# Signed circulants at the Ramanujan bound

Proof of arXiv:2607.18334: for even `n ≥ 10`, the signed adjacency matrix `signedAdj n` of the
circulant graph `C_n(1, 2)` (weight `+1` on step-1 edges and `(-1)^i` on step-2 edges `{i, i+2}`)
has spectral radius exactly `2√2`.

For the upper bound, expanding `∑ i, (A *ᵥ x) i ^ 2` reveals that all cross terms between the
step-1 and step-2 neighbors cancel after index shifts on `Fin n`, leaving
`∑ i, (x (i + 1) + x (i - 1)) ^ 2 + ∑ i, (x (i + 2) + x (i - 2)) ^ 2 ≤ 8 * ∑ i, x i ^ 2`.
For the lower bound, the alternating vector `v i = 1` (even `i`) and `v i = √2 - 1` (odd `i`)
is a nonzero eigenvector with eigenvalue `2√2`.
-/

namespace OMA.S_arxiv_2607_18334

private def sgn {n : ℕ} (i : Fin n) : ℝ := (-1 : ℝ) ^ (i : ℕ)

private lemma sgn_sq {n : ℕ} (i : Fin n) : sgn i ^ 2 = 1 := by
  simp [sgn, ← pow_mul]

private lemma fin_two_eq {n : ℕ} [NeZero n] : (2 : Fin n) = 1 + 1 := by
  ext; simp [Fin.val_add]

private lemma fin_three_eq {n : ℕ} [NeZero n] : (3 : Fin n) = 2 + 1 := by
  ext; simp [Fin.val_add]

private lemma sgn_add_one {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 1) = -sgn i := by
  unfold sgn
  have hval : ((i + 1 : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [hval]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt h, pow_succ]; ring
  · have hi : (i : ℕ) + 1 = n := by omega
    rw [hi, Nat.mod_self, pow_zero]
    obtain ⟨k, hk⟩ := hn_even
    have hi_odd : Odd (i : ℕ) := ⟨k - 1, by omega⟩
    rw [hi_odd.neg_one_pow]; norm_num

private lemma sgn_sub_one {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i - 1) = -sgn i := by
  have h := sgn_add_one hn_even hn (i - 1)
  rw [sub_add_cancel] at h
  linarith

private lemma sgn_add_two {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 2) = sgn i := by
  rw [fin_two_eq, ← add_assoc, sgn_add_one hn_even hn, sgn_add_one hn_even hn, neg_neg]

private lemma sgn_sub_two {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i - 2) = sgn i := by
  have h := sgn_add_two hn_even hn (i - 2)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma sgn_add_three {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 3) = -sgn i := by
  rw [fin_three_eq, ← add_assoc, sgn_add_one hn_even hn, sgn_add_two hn_even hn]

private lemma val_eq_add_one_mod_iff {n : ℕ} [NeZero n] (hn : 10 ≤ n) (i j : Fin n) :
    (j : ℕ) = ((i : ℕ) + 1) % n ↔ j = i + 1 := by
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]

private lemma val_eq_add_two_mod_iff {n : ℕ} [NeZero n] (hn : 10 ≤ n) (i j : Fin n) :
    (j : ℕ) = ((i : ℕ) + 2) % n ↔ j = i + 2 := by
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < n by omega)]

private lemma signedAdj_mulVec {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (x : Fin n → ℝ) (i : Fin n) :
    (signedAdj n).mulVec x i = (x (i + 1) + x (i - 1)) + sgn i * (x (i + 2) + x (i - 2)) := by
  simp only [Matrix.mulVec, dotProduct, signedAdj]
  have h1 : ∀ j : Fin n, ((j : ℕ) = ((i : ℕ) + 1) % n) ↔ j = i + 1 :=
    val_eq_add_one_mod_iff hn i
  have h2 : ∀ j : Fin n, ((i : ℕ) = ((j : ℕ) + 1) % n) ↔ j = i - 1 := fun j => by
    rw [val_eq_add_one_mod_iff hn j i]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  have h3 : ∀ j : Fin n, ((j : ℕ) = ((i : ℕ) + 2) % n) ↔ j = i + 2 :=
    val_eq_add_two_mod_iff hn i
  have h4 : ∀ j : Fin n, ((i : ℕ) = ((j : ℕ) + 2) % n) ↔ j = i - 2 := fun j => by
    rw [val_eq_add_two_mod_iff hn j i]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  simp_rw [h1, h2, h3, h4, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change x (i + 1) + x (i - 1) + sgn i * x (i + 2) + sgn (i - 2) * x (i - 2) = _
  rw [sgn_sub_two hn_even hn i]
  ring

private lemma sum_cross_one {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (sgn i * x (i + 1) * x (i + 2) + sgn i * x (i - 1) * x (i - 2)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin n, sgn i * x (i - 1) * x (i - 2) =
      ∑ i : Fin n, sgn (i + 3) * x ((i + 3) - 1) * x ((i + 3) - 2) :=
    (Equiv.sum_comp (Equiv.addRight (3 : Fin n)) (fun i => sgn i * x (i - 1) * x (i - 2))).symm
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sgn_add_three hn_even hn i]
  have ha : (i + 3 : Fin n) - 1 = i + 2 := by
    rw [fin_three_eq, ← add_assoc, add_sub_cancel_right]
  have hb : (i + 3 : Fin n) - 2 = i + 1 := by
    rw [fin_three_eq, fin_two_eq]; abel
  rw [ha, hb]
  ring

private lemma sum_cross_two {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (sgn i * x (i + 1) * x (i - 2) + sgn i * x (i - 1) * x (i + 2)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin n, sgn i * x (i - 1) * x (i + 2) =
      ∑ i : Fin n, sgn (i - 1) * x ((i - 1) - 1) * x ((i - 1) + 2) := by
    have := (Equiv.sum_comp (Equiv.addRight (-1 : Fin n))
      (fun i => sgn i * x (i - 1) * x (i + 2))).symm
    simpa [sub_eq_add_neg] using this
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sgn_sub_one hn_even hn i]
  have ha : (i - 1 : Fin n) - 1 = i - 2 := by
    rw [fin_two_eq]; abel
  have hb : (i - 1 : Fin n) + 2 = i + 1 := by
    rw [fin_two_eq]; abel
  rw [ha, hb]
  ring

private lemma sum_shift_sq {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin n, x (i + k) ^ 2 = ∑ i : Fin n, x i ^ 2 :=
  Equiv.sum_comp (Equiv.addRight k) (fun i => x i ^ 2)

private lemma mulVec_norm_sq_le {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 ≤ 8 * ∑ i : Fin n, x i ^ 2 := by
  have hexpand : ∀ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 =
      (x (i + 1) + x (i - 1)) ^ 2 + (x (i + 2) + x (i - 2)) ^ 2 +
      2 * (sgn i * x (i + 1) * x (i + 2) + sgn i * x (i - 1) * x (i - 2)) +
      2 * (sgn i * x (i + 1) * x (i - 2) + sgn i * x (i - 1) * x (i + 2)) := by
    intro i
    rw [signedAdj_mulVec hn_even hn x i]
    have hs := sgn_sq i
    nlinarith
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_cross_one hn_even hn x, sum_cross_two hn_even hn x, mul_zero, add_zero, add_zero]
  have hle1 : ∑ i : Fin n, (x (i + 1) + x (i - 1)) ^ 2 ≤
      ∑ i : Fin n, (2 * x (i + 1) ^ 2 + 2 * x (i - 1) ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x (i + 1) - x (i - 1))]
  have hle2 : ∑ i : Fin n, (x (i + 2) + x (i - 2)) ^ 2 ≤
      ∑ i : Fin n, (2 * x (i + 2) ^ 2 + 2 * x (i - 2) ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x (i + 2) - x (i - 2))]
  have hs1 : ∑ i : Fin n, (2 * x (i + 1) ^ 2 + 2 * x (i - 1) ^ 2) = 4 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm1 : ∑ i : Fin n, x (i - 1) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      simpa [sub_eq_add_neg] using sum_shift_sq x (-1)
    rw [sum_shift_sq x 1, hm1]; ring
  have hs2 : ∑ i : Fin n, (2 * x (i + 2) ^ 2 + 2 * x (i - 2) ^ 2) = 4 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm2 : ∑ i : Fin n, x (i - 2) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      simpa [sub_eq_add_neg] using sum_shift_sq x (-2)
    rw [sum_shift_sq x 2, hm2]; ring
  linarith

private lemma abs_le_of_mem_spectrum {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (signedAdj n)) : |μ| ≤ 2 * √2 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨x, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hAx : (signedAdj n).mulVec x = μ • x := by
    ext i
    have hi := congr_fun hMx i
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hbound := mulVec_norm_sq_le hn_even hn x
  have hnorm_eq : ∑ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 = μ ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [hAx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hnorm_eq] at hbound
  have hpos : 0 < ∑ i : Fin n, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hμ_sq : μ ^ 2 ≤ 8 := by nlinarith
  have h2sq : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnonneg : 0 ≤ 2 * √2 := by positivity
  rw [← sq_abs] at hμ_sq
  nlinarith [abs_nonneg μ]

private noncomputable def topEigenvector (n : ℕ) : Fin n → ℝ :=
  fun i => if Even (i : ℕ) then 1 else √2 - 1

private lemma topEigenvector_mulVec {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (i : Fin n) :
    (signedAdj n).mulVec (topEigenvector n) i = (2 * √2) * topEigenvector n i := by
  rw [signedAdj_mulVec hn_even hn]
  have hparity : ∀ j : Fin n, Even (j : ℕ) ↔ sgn j = 1 := fun j => by
    unfold sgn
    constructor
    · intro hj; exact hj.neg_one_pow
    · intro h
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at h
      norm_num at h
  have h1 : Even ((i + 1 : Fin n) : ℕ) ↔ ¬Even (i : ℕ) := by
    rw [hparity, hparity, sgn_add_one hn_even hn]
    rcases sq_eq_one_iff.mp (sgn_sq i) with hs | hs <;> simp [hs] <;> norm_num
  have h2 : Even ((i - 1 : Fin n) : ℕ) ↔ ¬Even (i : ℕ) := by
    rw [hparity, hparity, sgn_sub_one hn_even hn]
    rcases sq_eq_one_iff.mp (sgn_sq i) with hs | hs <;> simp [hs] <;> norm_num
  have h3 : Even ((i + 2 : Fin n) : ℕ) ↔ Even (i : ℕ) := by
    rw [hparity, hparity, sgn_add_two hn_even hn]
  have h4 : Even ((i - 2 : Fin n) : ℕ) ↔ Even (i : ℕ) := by
    rw [hparity, hparity, sgn_sub_two hn_even hn]
  unfold topEigenvector
  by_cases hi : Even (i : ℕ)
  · have hs : sgn i = 1 := (hparity i).mp hi
    simp only [hi, h1, h2, h3, h4, not_true_eq_false, ↓reduceIte, hs]
    ring
  · have hs : sgn i = -1 := by
      rw [Nat.not_even_iff_odd] at hi
      exact hi.neg_one_pow
    simp only [hi, h1, h2, h3, h4, not_false_eq_true, ↓reduceIte, hs]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith

private lemma two_sqrt_two_mem_spectrum {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) :
    2 * √2 ∈ spectrum ℝ (signedAdj n) := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have hv_ne : topEigenvector n ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    simp [topEigenvector] at h0
  have hMv : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (2 * √2) - signedAdj n).mulVec
      (topEigenvector n) = 0 := by
    ext i
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [topEigenvector_mulVec hn_even hn i]
    ring
  have hzero : topEigenvector n = 0 := by
    calc topEigenvector n
        = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (topEigenvector n) := (Matrix.one_mulVec _).symm
      _ = (u.inv * u.val).mulVec (topEigenvector n) := by rw [u.inv_val]
      _ = u.inv.mulVec (u.val.mulVec (topEigenvector n)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = u.inv.mulVec 0 := by rw [hu, hMv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv_ne hzero

end OMA.S_arxiv_2607_18334

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_18334.main := by
  intro n hn_even hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun μ hμ => OMA.S_arxiv_2607_18334.abs_le_of_mem_spectrum hn_even hn hμ,
    ⟨2 * √2, OMA.S_arxiv_2607_18334.two_sqrt_two_mem_spectrum hn_even hn,
      abs_of_nonneg (by positivity)⟩⟩
