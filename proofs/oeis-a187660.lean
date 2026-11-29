import OMAStatements.S_oeis_a187660

/-!
Proof of OEIS A187660 (Danzer matrix characteristic polynomial and Chebyshev roots).

For `n > 1` and each `j` with `1 ≤ j ≤ n`, let `m_j` be the odd integer `j` (if `j` is odd)
or `2*n + 1 - j` (if `j` is even), and set `α_j = m_j * π / (2*n + 1)`,
`t_j = (-1)^((m_j - 1) / 2) * (α_j / 2)`, and `λ_j = 1 / (2 * sin t_j)`.
1. `S (n - 1) (2 * (-1)^(j+1) * cos (j * π / (2*n + 1))) = S (n - 1) (2 * cos α_j) = λ_j`.
2. The nonzero vector `v_k = sin ((k + 1) * α_j)` satisfies `D_n *ᵥ v = λ_j • v`,
   so `λ_j` is a root of `(danzer n).charpoly` (proving Part (ii)).
3. Using the trigonometric binomial identities
   `E_a(t) * cos t = cos ((2a + 1) * t)` and `O_b(t) * cos t = sin (2b * t)`,
   the target monic polynomial `P_n` also vanishes at every `λ_j`.
4. The `n` values `λ_1, ..., λ_n` are pairwise distinct, so the monic degree-`n` polynomials
   `(danzer n).charpoly` and `P_n` coincide (proving Part (i)).
-/

namespace OMA.P_oeis_a187660

open OMA.S_oeis_a187660
open Polynomial

private def mVal (n j : ℕ) : ℕ :=
  if j % 2 = 1 then j else 2 * n + 1 - j

private noncomputable def alpha (n j : ℕ) : ℝ :=
  (mVal n j : ℝ) * Real.pi / (2 * (n : ℝ) + 1)

private noncomputable def sSign (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((m - 1) / 2)

private noncomputable def tVal (n j : ℕ) : ℝ :=
  sSign (mVal n j) * (alpha n j / 2)

private noncomputable def lam (n j : ℕ) : ℝ :=
  1 / (2 * Real.sin (tVal n j))

private noncomputable def targetPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k)

private noncomputable def Esum (a : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (a + 1),
    (-1 : ℝ) ^ r * (((a + r).choose (2 * r) : ℕ) : ℝ) * (2 * Real.sin t) ^ (2 * r)

private noncomputable def Osum (b : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range b,
    (-1 : ℝ) ^ r * (((b + r).choose (2 * r + 1) : ℕ) : ℝ) * (2 * Real.sin t) ^ (2 * r + 1)

private lemma mVal_odd {n j : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n) : mVal n j % 2 = 1 := by
  unfold mVal
  split_ifs <;> omega

private lemma mVal_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 1 ≤ mVal n j := by
  unfold mVal
  split_ifs <;> omega

private lemma mVal_lt {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : mVal n j < 2 * n + 1 := by
  unfold mVal
  split_ifs <;> omega

private lemma mVal_injOn {n j1 j2 : ℕ} (h1a : 1 ≤ j1) (h1b : j1 ≤ n)
    (h2a : 1 ≤ j2) (h2b : j2 ≤ n) (heq : mVal n j1 = mVal n j2) : j1 = j2 := by
  unfold mVal at heq
  split_ifs at heq <;> omega

private lemma sSign_sq (m : ℕ) : sSign m * sSign m = 1 := by
  unfold sSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma sSign_ne_zero (m : ℕ) : sSign m ≠ 0 := by
  unfold sSign
  exact pow_ne_zero _ (by norm_num)

private lemma abs_sSign (m : ℕ) : |sSign m| = 1 := by
  unfold sSign
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma sin_neg_one_pow_mul (k : ℕ) (x : ℝ) :
    Real.sin ((-1 : ℝ) ^ k * x) = (-1 : ℝ) ^ k * Real.sin x := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rw [← two_mul, pow_mul]
    norm_num
  · subst hr
    rw [pow_add, pow_mul]
    norm_num

private lemma cos_neg_one_pow_mul (k : ℕ) (x : ℝ) :
    Real.cos ((-1 : ℝ) ^ k * x) = Real.cos x := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rw [← two_mul, pow_mul]
    norm_num
  · subst hr
    rw [pow_add, pow_mul]
    norm_num

private lemma sin_odd_pi_div_two (q : ℕ) :
    Real.sin (((2 * q + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ q := by
  induction q with
  | zero =>
    simp [Real.sin_pi_div_two]
  | succ q ih =>
    have harg : (((2 * (q + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
        (((2 * q + 1 : ℕ) : ℝ) * (Real.pi / 2)) + Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma cos_odd_pi_div_two (q : ℕ) :
    Real.cos (((2 * q + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
  induction q with
  | zero =>
    simp [Real.cos_pi_div_two]
  | succ q ih =>
    have harg : (((2 * (q + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
        (((2 * q + 1 : ℕ) : ℝ) * (Real.pi / 2)) + Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_pi, ih, neg_zero]

private lemma S_two_cos (r : ℕ) (α : ℝ) :
    S r (2 * Real.cos α) * Real.sin α = Real.sin (((r + 1 : ℕ) : ℝ) * α) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      simp [S]
    | 1 =>
      simp only [S]
      have h2 : (((1 + 1 : ℕ) : ℝ) * α) = 2 * α := by push_cast; ring
      rw [h2, Real.sin_two_mul]
      ring
    | r + 2 =>
      simp only [S]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hmul : (2 * Real.cos α * S (r + 1) (2 * Real.cos α) - S r (2 * Real.cos α)) *
          Real.sin α = 2 * Real.cos α * (S (r + 1) (2 * Real.cos α) * Real.sin α) -
            S r (2 * Real.cos α) * Real.sin α := by ring
      rw [hmul, ih1, ih0]
      have hadd : (((r + 2 + 1 : ℕ) : ℝ) * α) = (((r + 1 + 1 : ℕ) : ℝ) * α) + α := by
        push_cast; ring
      have hsub : (((r + 1 : ℕ) : ℝ) * α) = (((r + 1 + 1 : ℕ) : ℝ) * α) - α := by
        push_cast; ring
      rw [hadd, hsub, Real.sin_add, Real.sin_sub]
      ring

private lemma phi_eq_two_cos_alpha {n j : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n) :
    2 * (-1 : ℝ) ^ (j + 1) * Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) =
      2 * Real.cos (alpha n j) := by
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  unfold alpha mVal
  by_cases hodd : j % 2 = 1
  · rw [if_pos hodd]
    have hev : Even (j + 1) := by
      refine ⟨(j + 1) / 2, ?_⟩
      omega
    rw [hev.neg_one_pow]
    ring
  · rw [if_neg hodd]
    have hodd' : Odd (j + 1) := by
      refine ⟨j / 2, ?_⟩
      omega
    rw [hodd'.neg_one_pow]
    have hcast : ((2 * n + 1 - j : ℕ) : ℝ) = (2 * (n : ℝ) + 1) - (j : ℝ) := by
      have hle : j ≤ 2 * n + 1 := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have harg : ((2 * n + 1 - j : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ) + 1) =
        Real.pi - (j : ℝ) * Real.pi / (2 * (n : ℝ) + 1) := by
      rw [hcast]
      field_simp [hden]
    rw [harg, Real.cos_pi_sub]
    ring

private lemma alpha_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < alpha n j := by
  unfold alpha
  have hm : (0 : ℝ) < (mVal n j : ℝ) := by exact_mod_cast (show 0 < mVal n j by
    have := mVal_pos hj1 hjn; omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  exact div_pos (mul_pos hm hpi) hden

private lemma alpha_lt_pi {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : alpha n j < Real.pi := by
  unfold alpha
  have hm : (mVal n j : ℝ) < 2 * (n : ℝ) + 1 := by
    exact_mod_cast mVal_lt hj1 hjn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

private lemma sin_alpha_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < Real.sin (alpha n j) :=
  Real.sin_pos_of_pos_of_lt_pi (alpha_pos hj1 hjn) (alpha_lt_pi hj1 hjn)

private lemma sin_alpha_half_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < Real.sin (alpha n j / 2) := by
  have h1 : 0 < alpha n j / 2 := by linarith [alpha_pos hj1 hjn]
  have h2 : alpha n j / 2 < Real.pi := by linarith [alpha_lt_pi hj1 hjn, Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

private lemma cos_alpha_half_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < Real.cos (alpha n j / 2) := by
  have h1 : -(Real.pi / 2) < alpha n j / 2 := by linarith [alpha_pos hj1 hjn, Real.pi_pos]
  have h2 : alpha n j / 2 < Real.pi / 2 := by linarith [alpha_lt_pi hj1 hjn]
  exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

private lemma sin_tVal_eq {n j : ℕ} :
    Real.sin (tVal n j) = sSign (mVal n j) * Real.sin (alpha n j / 2) := by
  unfold tVal sSign
  exact sin_neg_one_pow_mul _ _

private lemma cos_tVal_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < Real.cos (tVal n j) := by
  unfold tVal sSign
  rw [cos_neg_one_pow_mul]
  exact cos_alpha_half_pos hj1 hjn

private lemma sin_tVal_ne_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Real.sin (tVal n j) ≠ 0 := by
  rw [sin_tVal_eq]
  exact mul_ne_zero (sSign_ne_zero _) (ne_of_gt (sin_alpha_half_pos hj1 hjn))

private lemma half_odd_mul_alpha {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((n : ℝ) + 1 / 2) * alpha n j =
      (((2 * ((mVal n j - 1) / 2) + 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hm_odd := mVal_odd hj1 hjn
  have hm_eq : 2 * ((mVal n j - 1) / 2) + 1 = mVal n j := by omega
  rw [hm_eq]
  unfold alpha
  field_simp [hden]

private lemma S_eq_lam {n j : ℕ} (hn : 1 < n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    S (n - 1) (2 * (-1 : ℝ) ^ (j + 1) * Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ) + 1))) =
      lam n j := by
  rw [phi_eq_two_cos_alpha hj1 hjn]
  have hsin_ne : Real.sin (alpha n j) ≠ 0 := ne_of_gt (sin_alpha_pos hj1 hjn)
  have hsh_ne : Real.sin (alpha n j / 2) ≠ 0 := ne_of_gt (sin_alpha_half_pos hj1 hjn)
  apply mul_right_cancel₀ hsin_ne
  rw [S_two_cos (n - 1) (alpha n j)]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have harg : (n : ℝ) * alpha n j =
      (((2 * ((mVal n j - 1) / 2) + 1 : ℕ) : ℝ) * (Real.pi / 2)) - alpha n j / 2 := by
    linarith [half_odd_mul_alpha hj1 hjn]
  rw [harg, Real.sin_sub, sin_odd_pi_div_two, cos_odd_pi_div_two]
  have hsin2 : Real.sin (alpha n j) = 2 * Real.sin (alpha n j / 2) * Real.cos (alpha n j / 2) := by
    have h := Real.sin_two_mul (alpha n j / 2)
    have h2 : 2 * (alpha n j / 2) = alpha n j := by ring
    rw [h2] at h
    exact h
  unfold lam
  rw [sin_tVal_eq, hsin2]
  have hss : sSign (mVal n j) * sSign (mVal n j) = 1 := sSign_sq _
  have hss_ne : sSign (mVal n j) ≠ 0 := sSign_ne_zero _
  unfold sSign at hss hss_ne ⊢
  field_simp [hsh_ne, hss_ne]
  rw [zero_mul, sub_zero, ← mul_assoc, hss, one_mul]

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have ha : a = b + 1 := by omega
      subst ha
      simp

private lemma two_sin_half_mul_sin (α : ℝ) (k : ℕ) :
    2 * Real.sin (α / 2) * Real.sin (((k + 1 : ℕ) : ℝ) * α) =
      Real.cos (((k : ℝ) + 1 / 2) * α) - Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * α) := by
  have h1 : (((k : ℝ) + 1 / 2) * α) = (((k + 1 : ℕ) : ℝ) * α) - α / 2 := by
    push_cast; ring
  have h2 : ((((k + 1 : ℕ) : ℝ) + 1 / 2) * α) = (((k + 1 : ℕ) : ℝ) * α) + α / 2 := by
    push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma danzer_eigenvector {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    let D : Matrix (Fin n) (Fin n) ℝ := (danzer n).map (Int.castRingHom ℝ)
    let v : Fin n → ℝ := fun k => Real.sin (((k.val + 1 : ℕ) : ℝ) * alpha n j)
    Matrix.mulVec D v = lam n j • v := by
  intro D v
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsh_ne : Real.sin (alpha n j / 2) ≠ 0 := ne_of_gt (sin_alpha_half_pos hj1 hjn)
  have h2sh_ne : 2 * Real.sin (alpha n j / 2) ≠ 0 := mul_ne_zero two_ne_zero hsh_ne
  apply mul_left_cancel₀ h2sh_ne
  have hrhs : 2 * Real.sin (alpha n j / 2) * (lam n j * v i) = sSign (mVal n j) * v i := by
    unfold lam
    rw [sin_tVal_eq]
    have hss := sSign_sq (mVal n j)
    have hss_ne := sSign_ne_zero (mVal n j)
    field_simp [hsh_ne, hss_ne]
    rw [sq, hss, one_mul]
  rw [hrhs]
  have hDv : (Matrix.mulVec D v) i =
      ∑ k ∈ Finset.Ico (n - 1 - i.val) n, Real.sin (((k + 1 : ℕ) : ℝ) * alpha n j) := by
    simp only [Matrix.mulVec, dotProduct, D, Matrix.map_apply, danzer, eq_intCast]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((if n ≤ i.val + k + 1 then (1 : ℤ) else 0 : ℤ) : ℝ) *
        Real.sin (((k + 1 : ℕ) : ℝ) * alpha n j))]
    have hflt : Finset.Ico (n - 1 - i.val) n =
        (Finset.range n).filter (fun k => n - 1 - i.val ≤ k) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [Finset.mem_range] at hk
    by_cases hcond : n - 1 - i.val ≤ k
    · have hc : n ≤ i.val + k + 1 := by omega
      simp [hcond, hc]
    · have hc : ¬ (n ≤ i.val + k + 1) := by omega
      simp [hcond, hc]
  rw [hDv, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.Ico (n - 1 - i.val) n,
      2 * Real.sin (alpha n j / 2) * Real.sin (((k + 1 : ℕ) : ℝ) * alpha n j) =
      ∑ k ∈ Finset.Ico (n - 1 - i.val) n,
        (Real.cos (((k : ℝ) + 1 / 2) * alpha n j) -
          Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * alpha n j)) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    exact two_sin_half_mul_sin (alpha n j) k
  rw [hterm, sum_Ico_telescope (fun k => Real.cos (((k : ℝ) + 1 / 2) * alpha n j)) (by omega)]
  have htop : Real.cos (((n : ℝ) + 1 / 2) * alpha n j) = 0 := by
    rw [half_odd_mul_alpha hj1 hjn, cos_odd_pi_div_two]
  have hbot_arg : (((n - 1 - i.val : ℕ) : ℝ) + 1 / 2) * alpha n j =
      (((2 * ((mVal n j - 1) / 2) + 1 : ℕ) : ℝ) * (Real.pi / 2)) -
        ((i.val + 1 : ℕ) : ℝ) * alpha n j := by
    have hsub : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i.val : ℝ) := by
      have hi : i.val + 1 ≤ n := i.isLt
      have h1 : n - 1 - i.val + (i.val + 1) = n := by omega
      have h2 : ((n - 1 - i.val + (i.val + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    rw [hsub]
    have hhalf := half_odd_mul_alpha hj1 hjn
    push_cast at hhalf ⊢
    linarith
  rw [htop, sub_zero, hbot_arg, Real.cos_sub, cos_odd_pi_div_two, sin_odd_pi_div_two]
  simp only [zero_mul, zero_add, v, sSign]

private lemma aeval_charpoly_eq_zero_of_eigen {n j : ℕ} (hn : 1 < n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    aeval (lam n j) (danzer n).charpoly = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := (danzer n).map (Int.castRingHom ℝ)
  let v : Fin n → ℝ := fun k => Real.sin (((k.val + 1 : ℕ) : ℝ) * alpha n j)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h00 : v ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
    have hpos : 0 < v ⟨0, by omega⟩ := by
      simp only [v, Nat.zero_add, Nat.cast_one, one_mul]
      exact sin_alpha_pos hj1 hjn
    linarith
  have heig : Matrix.mulVec D v = lam n j • v := danzer_eigenvector hj1 hjn
  have hsub_mul : Matrix.mulVec (Matrix.scalar (Fin n) (lam n j) - D) v = 0 := by
    rw [Matrix.sub_mulVec, heig]
    funext i
    simp [Matrix.scalar_apply]
  have hdet : (Matrix.scalar (Fin n) (lam n j) - D).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hsub_mul⟩
  have hchar_map : ((danzer n).charpoly).map (Int.castRingHom ℝ) = D.charpoly := by
    simpa [D] using (Matrix.charpoly_map (danzer n) (Int.castRingHom ℝ)).symm
  have heval : eval (lam n j) D.charpoly = (Matrix.scalar (Fin n) (lam n j) - D).det := by
    unfold Matrix.charpoly
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hab]
  have hf : algebraMap ℤ ℝ = Int.castRingHom ℝ := rfl
  rw [aeval_def, eval₂_eq_eval_map, hf, hchar_map, heval, hdet]

private lemma Esum_step (a : ℕ) (t : ℝ) :
    Esum (a + 1) t - Esum a t = -(2 * Real.sin t) * Osum (a + 1) t := by
  unfold Esum Osum
  set y : ℝ := 2 * Real.sin t
  rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ r * (((a + 1 + r).choose (2 * r) : ℕ) : ℝ) * y ^ (2 * r)) (a + 1)]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' _ a]
  have h0 : (-1 : ℝ) ^ 0 * (((a + 1 + 0).choose (2 * 0) : ℕ) : ℝ) * y ^ (2 * 0) -
      (-1 : ℝ) ^ 0 * (((a + 0).choose (2 * 0) : ℕ) : ℝ) * y ^ (2 * 0) = 0 := by
    simp
  rw [h0, add_zero]
  rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ r * (((a + 1 + r).choose (2 * r + 1) : ℕ) : ℝ) * y ^ (2 * r + 1)) a]
  rw [mul_add (-y)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    have hch : (a + 1 + (s + 1)).choose (2 * (s + 1)) =
        (a + (s + 1)).choose (2 * s + 1) + (a + (s + 1)).choose (2 * (s + 1)) := by
      have h1 : a + 1 + (s + 1) = (a + (s + 1)) + 1 := by omega
      have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
    have hchR : (((a + 1 + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ) -
        (((a + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ) =
        (((a + 1 + s).choose (2 * s + 1) : ℕ) : ℝ) := by
      have hidx : a + (s + 1) = a + 1 + s := by omega
      rw [hch, Nat.cast_add, hidx]
      ring
    have hp : y ^ (2 * (s + 1)) = y * y ^ (2 * s + 1) := by
      have : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    calc (-1 : ℝ) ^ (s + 1) * (((a + 1 + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ) * y ^ (2 * (s + 1)) -
          (-1 : ℝ) ^ (s + 1) * (((a + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ) * y ^ (2 * (s + 1))
        = (-1 : ℝ) ^ (s + 1) * ((((a + 1 + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ) -
            (((a + (s + 1)).choose (2 * (s + 1)) : ℕ) : ℝ)) * y ^ (2 * (s + 1)) := by ring
      _ = (-1 : ℝ) ^ (s + 1) * (((a + 1 + s).choose (2 * s + 1) : ℕ) : ℝ) * (y * y ^ (2 * s + 1)) := by
            rw [hchR, hp]
      _ = -y * ((-1 : ℝ) ^ s * (((a + 1 + s).choose (2 * s + 1) : ℕ) : ℝ) * y ^ (2 * s + 1)) := by
            rw [pow_succ]; ring
  · have hc1 : (a + 1 + (a + 1)).choose (2 * (a + 1)) = 1 := by
      have : a + 1 + (a + 1) = 2 * (a + 1) := by omega
      rw [this, Nat.choose_self]
    have hc2 : (a + 1 + a).choose (2 * a + 1) = 1 := by
      have : a + 1 + a = 2 * a + 1 := by omega
      rw [this, Nat.choose_self]
    rw [hc1, hc2, Nat.cast_one]
    have hp : y ^ (2 * (a + 1)) = y * y ^ (2 * a + 1) := by
      have : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hp, pow_succ]
    ring

private lemma Osum_step (b : ℕ) (t : ℝ) :
    Osum (b + 1) t - Osum b t = (2 * Real.sin t) * Esum b t := by
  unfold Osum Esum
  set y : ℝ := 2 * Real.sin t
  rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ r * (((b + 1 + r).choose (2 * r + 1) : ℕ) : ℝ) * y ^ (2 * r + 1)) b]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ r * (((b + r).choose (2 * r) : ℕ) : ℝ) * y ^ (2 * r)) b]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    have hch : (b + 1 + r).choose (2 * r + 1) =
        (b + r).choose (2 * r) + (b + r).choose (2 * r + 1) := by
      have h1 : b + 1 + r = (b + r) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
    have hchR : (((b + 1 + r).choose (2 * r + 1) : ℕ) : ℝ) -
        (((b + r).choose (2 * r + 1) : ℕ) : ℝ) =
        (((b + r).choose (2 * r) : ℕ) : ℝ) := by
      rw [hch, Nat.cast_add]
      ring
    calc (-1 : ℝ) ^ r * (((b + 1 + r).choose (2 * r + 1) : ℕ) : ℝ) * y ^ (2 * r + 1) -
          (-1 : ℝ) ^ r * (((b + r).choose (2 * r + 1) : ℕ) : ℝ) * y ^ (2 * r + 1)
        = (-1 : ℝ) ^ r * ((((b + 1 + r).choose (2 * r + 1) : ℕ) : ℝ) -
            (((b + r).choose (2 * r + 1) : ℕ) : ℝ)) * y ^ (2 * r + 1) := by ring
      _ = (-1 : ℝ) ^ r * (((b + r).choose (2 * r) : ℕ) : ℝ) * (y ^ (2 * r) * y) := by
            rw [hchR, pow_succ]
      _ = y * ((-1 : ℝ) ^ r * (((b + r).choose (2 * r) : ℕ) : ℝ) * y ^ (2 * r)) := by ring
  · have hc1 : (b + 1 + b).choose (2 * b + 1) = 1 := by
      have : b + 1 + b = 2 * b + 1 := by omega
      rw [this, Nat.choose_self]
    have hc2 : (b + b).choose (2 * b) = 1 := by
      have : b + b = 2 * b := by omega
      rw [this, Nat.choose_self]
    rw [hc1, hc2, Nat.cast_one, pow_succ]
    ring

private lemma Esum_Osum_trig (m : ℕ) (t : ℝ) :
    Esum m t * Real.cos t = Real.cos (((2 * m + 1 : ℕ) : ℝ) * t) ∧
    Osum m t * Real.cos t = Real.sin (((2 * m : ℕ) : ℝ) * t) := by
  induction m with
  | zero =>
    simp [Esum, Osum]
  | succ m ih =>
    have hO : Osum (m + 1) t * Real.cos t = Real.sin (((2 * (m + 1) : ℕ) : ℝ) * t) := by
      have hstep := Osum_step m t
      have h1 : Osum (m + 1) t * Real.cos t =
          Osum m t * Real.cos t + 2 * Real.sin t * (Esum m t * Real.cos t) := by
        linarith [congrArg (· * Real.cos t) hstep]
      rw [h1, ih.1, ih.2]
      have ha : (((2 * (m + 1) : ℕ) : ℝ) * t) = (((2 * m + 1 : ℕ) : ℝ) * t) + t := by
        push_cast; ring
      have hb : (((2 * m : ℕ) : ℝ) * t) = (((2 * m + 1 : ℕ) : ℝ) * t) - t := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    have hE : Esum (m + 1) t * Real.cos t = Real.cos (((2 * (m + 1) + 1 : ℕ) : ℝ) * t) := by
      have hstep := Esum_step m t
      have h1 : Esum (m + 1) t * Real.cos t =
          Esum m t * Real.cos t - 2 * Real.sin t * (Osum (m + 1) t * Real.cos t) := by
        linarith [congrArg (· * Real.cos t) hstep]
      rw [h1, ih.1, hO]
      have ha : (((2 * (m + 1) + 1 : ℕ) : ℝ) * t) = (((2 * (m + 1) : ℕ) : ℝ) * t) + t := by
        push_cast; ring
      have hb : (((2 * m + 1 : ℕ) : ℝ) * t) = (((2 * (m + 1) : ℕ) : ℝ) * t) - t := by
        push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    exact ⟨hE, hO⟩

private lemma sum_range_even_odd (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), f k =
      (∑ r ∈ Finset.range (n / 2 + 1), f (2 * r)) +
        (∑ r ∈ Finset.range ((n + 1) / 2), f (2 * r + 1)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have h1 : (n + 1) / 2 = q := by omega
      have h2 : n / 2 = q - 1 := by omega
      have h3 : (n + 1 + 1) / 2 = q := by omega
      have hqpos : 1 ≤ q := by omega
      have h4 : n / 2 + 1 = q := by omega
      rw [h1, h3, h4, Finset.sum_range_succ (fun r => f (2 * r)) q]
      have h2q : 2 * q = n + 1 := by omega
      rw [h2q]
      ring
    · have h1 : (n + 1) / 2 = q := by omega
      have h2 : n / 2 = q := by omega
      have h3 : (n + 1 + 1) / 2 = q + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (fun r => f (2 * r + 1)) q]
      have h2q : 2 * q + 1 = n + 1 := by omega
      rw [h2q]
      ring

private lemma targetPoly_aeval_formula (n : ℕ) (t : ℝ) (hy : 2 * Real.sin t ≠ 0) :
    (2 * Real.sin t) ^ n * aeval (1 / (2 * Real.sin t)) (targetPoly n) * Real.cos t =
      Real.cos (((2 * (n / 2) + 1 : ℕ) : ℝ) * t) -
        Real.sin (((2 * ((n + 1) / 2) : ℕ) : ℝ) * t) := by
  set y : ℝ := 2 * Real.sin t
  have h1 : y ^ n * aeval (1 / y) (targetPoly n) =
      ∑ k ∈ Finset.range (n + 1), (T n k : ℝ) * y ^ k := by
    unfold targetPoly
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, aeval_C, map_pow, aeval_X, eq_intCast]
    have hpow : y ^ n * (1 / y) ^ (n - k) = y ^ k := by
      have hne : y ^ (n - k) ≠ 0 := pow_ne_zero _ hy
      calc y ^ n * (1 / y) ^ (n - k)
          = (y ^ (n - k) * y ^ k) * (1 / y) ^ (n - k) := by
              rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = y ^ k := by
              rw [one_div, inv_pow]
              field_simp [hne]
    calc y ^ n * ((T n k : ℝ) * (1 / y) ^ (n - k))
        = (T n k : ℝ) * (y ^ n * (1 / y) ^ (n - k)) := by ring
      _ = (T n k : ℝ) * y ^ k := by rw [hpow]
  rw [h1, sum_range_even_odd n (fun k => (T n k : ℝ) * y ^ k)]
  have heven : ∑ r ∈ Finset.range (n / 2 + 1), (T n (2 * r) : ℝ) * y ^ (2 * r) = Esum (n / 2) t := by
    unfold Esum
    refine Finset.sum_congr rfl ?_
    intro r _
    unfold T
    have h3 : 3 * (2 * r) / 2 = 3 * r := by omega
    have hdiv : (n + 2 * r) / 2 = n / 2 + r := by omega
    rw [h3, hdiv]
    push_cast
    have hsgn : (-1 : ℝ) ^ (3 * r) = (-1 : ℝ) ^ r := by
      rw [pow_mul]
      norm_num
    rw [hsgn]
  have hodd : ∑ r ∈ Finset.range ((n + 1) / 2), (T n (2 * r + 1) : ℝ) * y ^ (2 * r + 1) =
      -Osum ((n + 1) / 2) t := by
    unfold Osum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    unfold T
    have h3 : 3 * (2 * r + 1) / 2 = 3 * r + 1 := by omega
    have hdiv : (n + (2 * r + 1)) / 2 = (n + 1) / 2 + r := by omega
    rw [h3, hdiv]
    push_cast
    have hsgn : (-1 : ℝ) ^ (3 * r + 1) = -((-1 : ℝ) ^ r) := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hsgn]
    ring
  rw [heven, hodd, ← sub_eq_add_neg, sub_mul]
  rw [(Esum_Osum_trig (n / 2) t).1, (Esum_Osum_trig ((n + 1) / 2) t).2]

private lemma aeval_targetPoly_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    aeval (lam n j) (targetPoly n) = 0 := by
  have hy : 2 * Real.sin (tVal n j) ≠ 0 := mul_ne_zero two_ne_zero (sin_tVal_ne_zero hj1 hjn)
  have hcos : Real.cos (tVal n j) ≠ 0 := ne_of_gt (cos_tVal_pos hj1 hjn)
  have hprod : (2 * Real.sin (tVal n j)) ^ n * aeval (lam n j) (targetPoly n) *
      Real.cos (tVal n j) = 0 := by
    unfold lam
    rw [targetPoly_aeval_formula n (tVal n j) hy]
    set q := (mVal n j - 1) / 2
    have hm_odd := mVal_odd hj1 hjn
    have hm_eq : 2 * q + 1 = mVal n j := by omega
    have h2n1 : (2 * (n : ℝ) + 1) * tVal n j = (-1 : ℝ) ^ q * ((2 * q + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
      unfold tVal sSign alpha
      have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hq_simp : (mVal n j - 1) / 2 = q := rfl
      rw [hq_simp, ← hm_eq]
      field_simp [hden]
    have hshift : ∃ k : ℤ, (2 * (n : ℝ) + 1) * tVal n j = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      rw [h2n1]
      rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
      · refine ⟨(s : ℤ), ?_⟩
        rw [hs, ← two_mul, pow_mul]
        norm_num
        ring
      · refine ⟨-((s + 1 : ℕ) : ℤ), ?_⟩
        rw [hs, pow_add, pow_mul]
        norm_num
        ring
    rcases hshift with ⟨k, hk⟩
    have hAB : (2 * (n / 2) + 1) + 2 * ((n + 1) / 2) = 2 * n + 1 := by omega
    have harg : (((2 * (n / 2) + 1 : ℕ) : ℝ) * tVal n j) =
        (Real.pi / 2 - (((2 * ((n + 1) / 2) : ℕ) : ℝ) * tVal n j)) + (k : ℝ) * (2 * Real.pi) := by
      have hABr : (((2 * (n / 2) + 1 : ℕ) : ℝ) + ((2 * ((n + 1) / 2) : ℕ) : ℝ)) = 2 * (n : ℝ) + 1 := by
        exact_mod_cast hAB
      linear_combination (tVal n j) * hABr + hk
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two_sub, sub_self]
  have h1 : (2 * Real.sin (tVal n j)) ^ n * aeval (lam n j) (targetPoly n) = 0 :=
    mul_right_cancel₀ hcos (by simpa using hprod)
  exact mul_left_cancel₀ (pow_ne_zero n hy) (by simpa using h1)

private lemma lam_injOn (n : ℕ) : Set.InjOn (lam n) (Finset.Icc 1 n : Set ℕ) := by
  intro j1 hj1 j2 hj2 heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hj1 hj2
  have hsin : Real.sin (tVal n j1) = Real.sin (tVal n j2) := by
    unfold lam at heq
    have h1 := sin_tVal_ne_zero hj1.1 hj1.2
    have h2 := sin_tVal_ne_zero hj2.1 hj2.2
    field_simp [h1, h2] at heq
    linarith
  have ht_mem : ∀ j, 1 ≤ j → j ≤ n → tVal n j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro j h1 h2
    have ha1 := alpha_pos h1 h2
    have ha2 := alpha_lt_pi h1 h2
    have habs : |tVal n j| = alpha n j / 2 := by
      unfold tVal
      rw [abs_mul, abs_sSign, one_mul, abs_of_pos (by linarith)]
    have hle : |tVal n j| ≤ Real.pi / 2 := by linarith
    exact abs_le.mp hle
  have ht_eq : tVal n j1 = tVal n j2 :=
    Real.strictMonoOn_sin.injOn (ht_mem j1 hj1.1 hj1.2) (ht_mem j2 hj2.1 hj2.2) hsin
  have ha_eq : alpha n j1 = alpha n j2 := by
    have h1 : |tVal n j1| = alpha n j1 / 2 := by
      unfold tVal
      rw [abs_mul, abs_sSign, one_mul, abs_of_pos (by linarith [alpha_pos hj1.1 hj1.2])]
    have h2 : |tVal n j2| = alpha n j2 / 2 := by
      unfold tVal
      rw [abs_mul, abs_sSign, one_mul, abs_of_pos (by linarith [alpha_pos hj2.1 hj2.2])]
    rw [ht_eq] at h1
    linarith
  have hm_eq : mVal n j1 = mVal n j2 := by
    unfold alpha at ha_eq
    have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden] at ha_eq
    exact_mod_cast ha_eq
  exact mVal_injOn hj1.1 hj1.2 hj2.1 hj2.2 hm_eq

private lemma targetPoly_coeff_eq_zero_of_gt (n d : ℕ) (hd : n < d) :
    (targetPoly n).coeff d = 0 := by
  unfold targetPoly
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [coeff_C_mul, coeff_X_pow]
  have hne : d ≠ n - k := by omega
  simp [hne]

private lemma targetPoly_coeff_top (n : ℕ) : (targetPoly n).coeff n = 1 := by
  unfold targetPoly
  rw [finsetSum_coeff, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range n, (C (T n (k + 1)) * X ^ (n - (k + 1))).coeff n = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    rw [coeff_C_mul, coeff_X_pow]
    have hne : n ≠ n - (k + 1) := by omega
    simp [hne]
  rw [htail, zero_add, Nat.sub_zero, coeff_C_mul, coeff_X_pow_self, mul_one]
  unfold T
  simp

private lemma charpoly_eq_targetPoly {n : ℕ} (hn : 1 < n) :
    (danzer n).charpoly = targetPoly n := by
  let f := Int.castRingHom ℝ
  let P1 : Polynomial ℝ := (danzer n).charpoly.map f
  let P2 : Polynomial ℝ := (targetPoly n).map f
  let Q : Polynomial ℝ := P1 - P2
  have hdeg1 : (danzer n).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon1 : (danzer n).charpoly.Monic := Matrix.charpoly_monic (danzer n)
  have hQ_coeff : ∀ d, n ≤ d → Q.coeff d = 0 := by
    intro d hd
    simp only [Q, P1, P2, coeff_sub, coeff_map]
    rcases eq_or_lt_of_le hd with rfl | hlt
    · have h1 : (danzer n).charpoly.coeff n = 1 := by
        calc (danzer n).charpoly.coeff n
            = (danzer n).charpoly.coeff (danzer n).charpoly.natDegree := by rw [hdeg1]
          _ = 1 := hmon1.leadingCoeff
      rw [h1, targetPoly_coeff_top n, sub_self]
    · have h1 : (danzer n).charpoly.coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, targetPoly_coeff_eq_zero_of_gt n d hlt, map_zero, sub_self]
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hdegQ : Q.natDegree < n := by
      by_contra hge
      have hge' : n ≤ Q.natDegree := Nat.le_of_not_lt hge
      have hlc : Q.coeff Q.natDegree = 0 := hQ_coeff Q.natDegree hge'
      exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hlc
    let Sroots : Finset ℝ := (Finset.Icc 1 n).image (lam n)
    have hcard : Sroots.card = n := by
      rw [Finset.card_image_of_injOn (lam_injOn n), Nat.card_Icc]
      omega
    have hsub : ∀ x ∈ Sroots, x ∈ Q.roots := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      have h1 : eval (lam n j) P1 = 0 := by
        simpa [P1, f, aeval_def, eval₂_eq_eval_map] using aeval_charpoly_eq_zero_of_eigen hn hj.1 hj.2
      have h2 : eval (lam n j) P2 = 0 := by
        simpa [P2, f, aeval_def, eval₂_eq_eval_map] using aeval_targetPoly_eq_zero hj.1 hj.2
      simp [Q, h1, h2]
    have hle : Sroots.card ≤ Q.roots.card := by
      have hsub_ms : Sroots.val ≤ Q.roots := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a ∈ Sroots
        · rw [Multiset.count_eq_one_of_mem Sroots.nodup ha]
          exact Multiset.one_le_count_iff_mem.mpr (hsub a ha)
        · rw [Multiset.count_eq_zero_of_notMem ha]
          exact Nat.zero_le _
      exact Multiset.card_le_card hsub_ms
    have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  have hmap_eq : (danzer n).charpoly.map f = (targetPoly n).map f := sub_eq_zero.mp hQ_zero
  exact Polynomial.map_injective f Int.cast_injective hmap_eq

end OMA.P_oeis_a187660

theorem OMA.solution : type_of% @OMA.S_oeis_a187660.main := by
  intro n hn
  refine ⟨OMA.P_oeis_a187660.charpoly_eq_targetPoly hn, ?_⟩
  intro j hj1 hjn
  rw [OMA.P_oeis_a187660.S_eq_lam hn hj1 hjn]
  exact OMA.P_oeis_a187660.aeval_charpoly_eq_zero_of_eigen hn hj1 hjn
