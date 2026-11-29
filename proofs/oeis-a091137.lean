import OMAStatements.S_oeis_a091137

/-!
# Disproof of the conjectured denominators for the reversion of `Polylog(2, x)` (OEIS A091137)

The conjecture claims that for the series reversion `G` of `Li2 = ∑_{k ≥ 1} x^k / k^2`, the reduced
denominator of `(n+1)! [x^(n+1)] G` equals the Hirzebruch number `a n` for every `n`. This fails at
`n = 22`: the reduced denominator of `23! [x^23] G` is `547454472117564211200000`, while
`a 22 = 17 * 547454472117564211200000 = 9306726025998591590400000`.

Mathlib's `PowerSeries.substInv Li2` is a reversion of `Li2` (`subst_substInv_right`), with
coefficients `substInvFun Li2` defined by the recursion
`g (n+2) = - [x^(n+2)] Li2(∑_{i ≤ n+1} g i x^i)`. We mirror this recursion by a computable list
model (truncated polynomial products `pmul`, powers `ppow`, one recursion step `stepQ`), prove that
the model computes `substInvFun Li2 j` for `j ≤ 23`, and evaluate it with the kernel.
-/

namespace OMA.A091137Disproof

open PowerSeries OMA.S_oeis_a091137

/-! ## A computable model of truncated power series arithmetic -/

/-- Coefficients `0, ..., T - 1` of the product of two coefficient lists. -/
def pmul (T : ℕ) (p q : List ℚ) : List ℚ :=
  (List.range T).map fun n => ∑ i ∈ Finset.range (n + 1), p.getD i 0 * q.getD (n - i) 0

/-- Coefficients `0, ..., T - 1` of the `d`-th power of a coefficient list. -/
def ppow (T : ℕ) (p : List ℚ) : ℕ → List ℚ
  | 0 => (List.range T).map fun n => if n = 0 then 1 else 0
  | d + 1 => pmul T (ppow T p d) p

/-- Coefficients of `Li2`. -/
def Lq (d : ℕ) : ℚ := if d = 0 then 0 else 1 / (d : ℚ) ^ 2

/-- One step of the reversion recursion, given the coefficients `g 0, ..., g (len - 1)`. -/
def stepQ (l : List ℚ) : ℚ :=
  -∑ d ∈ Finset.range (l.length + 1), Lq d * (ppow (l.length + 1) l d).getD l.length 0

/-- The list `[g 0, ..., g n]` of reversion coefficients. -/
def build : ℕ → List ℚ
  | 0 => [0]
  | n + 1 => build n ++ [if n = 0 then 1 else stepQ (build n)]

lemma build_length (n : ℕ) : (build n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

/-! ## Correctness of the model -/

noncomputable section

lemma coeff_Li2 (k : ℕ) : coeff k Li2 = Lq k := by
  simp only [Li2, coeff_mk, Lq]

lemma coeff_one_Li2 : coeff 1 Li2 = 1 := by
  rw [coeff_Li2]
  norm_num [Lq]

/-- The (trivial) invertibility of the linear coefficient of `Li2`. -/
def instInv : Invertible (coeff 1 Li2) :=
  invertibleOfNonzero (by rw [coeff_one_Li2]; norm_num)

/-- The coefficients of Mathlib's reversion of `Li2`. -/
def sIF (n : ℕ) : ℚ := @substInvFun ℚ _ Li2 instInv n

/-- `l` represents the coefficients of `f` below `T`. -/
def Rep (T : ℕ) (f : PowerSeries ℚ) (l : List ℚ) : Prop := ∀ j < T, coeff j f = l.getD j 0

lemma getD_map_range (T : ℕ) (f : ℕ → ℚ) {j : ℕ} (hj : j < T) :
    ((List.range T).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

lemma rep_mul {T : ℕ} {f g : PowerSeries ℚ} {p q : List ℚ} (hf : Rep T f p) (hg : Rep T g q) :
    Rep T (f * g) (pmul T p q) := by
  intro j hj
  simp only [pmul, getD_map_range T _ hj]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => coeff i f * coeff k g)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hf i (by omega), hg (j - i) (by omega)]

lemma rep_one (T : ℕ) (p : List ℚ) : Rep T 1 (ppow T p 0) := by
  intro j hj
  simp only [ppow, getD_map_range T _ hj, coeff_one]

lemma rep_pow {T : ℕ} {f : PowerSeries ℚ} {p : List ℚ} (hf : Rep T f p) (d : ℕ) :
    Rep T (f ^ d) (ppow T p d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact rep_one T p
  | succ d ih =>
    rw [pow_succ]
    exact rep_mul ih hf

lemma coeff_subst_Li2 {B : PowerSeries ℚ} (hB : constantCoeff B = 0) (m : ℕ) :
    coeff m (subst B Li2) = ∑ d ∈ Finset.range (m + 1), Lq d * coeff m (B ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hB)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) ?_]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, coeff_Li2]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    obtain ⟨Bq, hBq⟩ := X_dvd_iff.mpr hB
    rw [hBq, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

lemma invOf_coeff_one : @Invertible.invOf ℚ _ _ (coeff 1 Li2) instInv = 1 := by
  rw [@invOf_eq_inv ℚ _ (coeff 1 Li2) instInv, coeff_one_Li2, inv_one]

lemma sIF_zero : sIF 0 = 0 := by
  simp [sIF, substInvFun]

lemma sIF_one : sIF 1 = 1 := by
  simp only [sIF, substInvFun]
  exact invOf_coeff_one

lemma sIF_succ_succ (m : ℕ) : sIF (m + 1 + 1) =
    -coeff (m + 1 + 1) (subst (∑ i : Fin (m + 1 + 1), C (sIF i.1) * X ^ i.1) Li2) := by
  simp only [sIF, substInvFun]
  rw [invOf_coeff_one, neg_mul, one_mul]

lemma coeff_poly (m j : ℕ) :
    coeff j (∑ i : Fin (m + 1 + 1), C (sIF i.1) * X ^ i.1 : PowerSeries ℚ) =
      if j < m + 1 + 1 then sIF j else 0 := by
  rw [map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if j = i then sIF i else 0) (m + 1 + 1),
    Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma build_spec : ∀ n, n ≤ 23 → ∀ j ≤ n, (build n).getD j 0 = sIF j := by
  intro n
  induction n with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [build, sIF_zero]
  | succ n ih =>
    intro hn j hj
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hb : build (0 + 1) = [0, 1] := rfl
      rw [hb]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp [sIF_zero]
      · simp [sIF_one]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hlen := build_length (m + 1)
      have hb : build (m + 1 + 1) = build (m + 1) ++ [stepQ (build (m + 1))] := by
        show build (m + 1) ++ [if m + 1 = 0 then 1 else stepQ (build (m + 1))] = _
        rw [if_neg (by omega)]
      rw [hb]
      rcases (show j ≤ m + 1 ∨ j = m + 1 + 1 by omega) with hjle | rfl
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih (by omega) j hjle
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp only [List.getD_cons_zero]
        -- identify the recursion step
        set B : PowerSeries ℚ := ∑ i : Fin (m + 1 + 1), C (sIF i.1) * X ^ i.1 with hB
        have hrep : Rep (m + 1 + 1 + 1) B (build (m + 1)) := by
          intro i hi
          rw [hB, coeff_poly]
          split_ifs with hlt
          · exact (ih (by omega) i (by omega)).symm
          · rw [List.getD_eq_default _ _ (by omega)]
        have hB0 : constantCoeff B = 0 := by
          rw [← coeff_zero_eq_constantCoeff_apply, hB, coeff_poly, if_pos (by omega), sIF_zero]
        rw [sIF_succ_succ, ← hB, coeff_subst_Li2 hB0, stepQ, hlen]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [rep_pow hrep d (m + 1 + 1) (by omega)]

/-! ## The counterexample at `n = 22` -/

lemma comp_den :
    (((Nat.factorial 23 : ℕ) : ℚ) * (build 23).getD 23 0).den = 547454472117564211200000 := by
  decide +kernel

lemma a_22 : a 22 = 9306726025998591590400000 := by
  unfold a
  rw [Finset.prod_filter]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

end

end OMA.A091137Disproof

open PowerSeries OMA.S_oeis_a091137 OMA.A091137Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091137.main) := by
  intro h
  letI : Invertible (coeff 1 Li2) := instInv
  have hL0 : constantCoeff Li2 = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_Li2]
    rfl
  have hQ0 : constantCoeff (substInv Li2) = 0 := constantCoeff_substInv Li2
  have hQ : subst (substInv Li2) Li2 = X := subst_substInv_right Li2 hL0
  have h22 := h (substInv Li2) hQ0 hQ 22
  have hc : coeff (22 + 1) (substInv Li2) = (build 23).getD 23 0 := by
    rw [build_spec 23 le_rfl 23 le_rfl]
    exact coeff_mk _ _
  rw [hc, a_22] at h22
  exact absurd (h22.symm.trans comp_den) (by norm_num)
