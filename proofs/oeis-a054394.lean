import OMAStatements.S_oeis_a054394

namespace A054394Aux
open Finset

def step (K l j : ℕ) : ℕ := if j < l ∨ (l = j ∧ l < K) ∨ j = l + 1 then 1 else 0

def f (K : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => ∑ l ∈ range (m + 1), f K m l * step K l j

lemma f_zero (K j : ℕ) : f K 0 j = if j = 0 then 1 else 0 := rfl
lemma f_succ (K m j : ℕ) : f K (m + 1) j = ∑ l ∈ range (m + 1), f K m l * step K l j := rfl

lemma f_eq_zero (K : ℕ) : ∀ m j, m < j → f K m j = 0 := by
  intro m
  induction m with
  | zero => intro j hj; simp [f_zero]; omega
  | succ m ih =>
    intro j hj
    rw [f_succ]
    apply sum_eq_zero
    intro l hl
    simp only [mem_range] at hl
    have : step K l j = 0 := by
      unfold step; rw [if_neg]; omega
    rw [this, mul_zero]

lemma f_succ_range (K m j N : ℕ) (hN : m + 1 ≤ N) :
    f K (m + 1) j = ∑ l ∈ range N, f K m l * step K l j := by
  rw [f_succ]
  apply sum_subset (range_subset_range.2 hN)
  intro l _ hl
  simp only [mem_range, not_lt] at hl
  rw [f_eq_zero K m l (by omega), zero_mul]

lemma matrix_eq (n : ℕ) (h0 : 0 < n) : ∀ m, m ≤ n → ∀ j : Fin n,
    ((OMA.S_oeis_a054394.M n) ^ m) ⟨0, h0⟩ j = f 6 m j.val := by
  intro m
  induction m with
  | zero =>
    intro _ j
    rw [pow_zero, Matrix.one_apply, f_zero]
    by_cases h : j.val = 0
    · rw [if_pos (Fin.ext h.symm), if_pos h]
    · rw [if_neg (fun e => h (by rw [← e])), if_neg h]
  | succ m ih =>
    intro hm j
    rw [pow_succ, Matrix.mul_apply, f_succ_range 6 m j.val n hm]
    rw [← Fin.sum_univ_eq_sum_range (fun l => f 6 m l * step 6 l j.val) n]
    apply sum_congr rfl
    intro l _
    rw [ih (by omega) l]
    congr 1

lemma a_eq (n : ℕ) : OMA.S_oeis_a054394.a n = f 6 n 0 := by
  unfold OMA.S_oeis_a054394.a
  split_ifs with h
  · exact matrix_eq n h n le_rfl ⟨0, h⟩
  · have : n = 0 := by omega
    subst this; rfl

def e (K i : ℕ) : ℕ := f K i 0
def g (K m : ℕ) : ℕ := ∑ h ∈ range (m + 1), f K m h

lemma step_succ (K l h : ℕ) : step K (l + 1) (h + 1) = step (K - 1) l h := by
  unfold step
  by_cases c : h < l ∨ (l = h ∧ l < K - 1) ∨ h = l + 1
  · rw [if_pos c, if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega)]

lemma step_zero_succ (K h : ℕ) : step K 0 (h + 1) = if h = 0 then 1 else 0 := by
  unfold step
  by_cases c : h = 0
  · rw [if_pos (by omega), if_pos c]
  · rw [if_neg (by omega), if_neg c]

lemma decomp (K : ℕ) : ∀ m h,
    f K (m + 1) (h + 1) = ∑ p ∈ antidiagonal m, e K p.1 * f (K - 1) p.2 h := by
  intro m
  induction m with
  | zero =>
    intro h
    simp [f_succ, f_zero, e, step_zero_succ]
  | succ m ih =>
    intro h
    rw [f_succ, sum_range_succ', Nat.sum_antidiagonal_succ']
    simp_rw [ih, step_succ, step_zero_succ, sum_mul]
    rw [sum_comm, add_comm]
    congr 1
    apply sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp_rw [mul_assoc, ← mul_sum]
    rw [f_succ_range (K - 1) p.2 h (m + 1) (by omega)]

lemma g_range (K j N : ℕ) (hN : j + 1 ≤ N) : g K j = ∑ h ∈ range N, f K j h := by
  unfold g
  apply sum_subset (range_subset_range.2 hN)
  intro l _ hl
  simp only [mem_range, not_lt] at hl
  exact f_eq_zero K j l (by omega)

lemma e_succ (K m : ℕ) : e K (m + 1) + (if 0 < K then 0 else e K m) = g K m := by
  unfold e g
  rw [f_succ, sum_range_succ', sum_range_succ']
  have h1 : ∀ l, step K (l + 1) 0 = 1 := fun l => by unfold step; rw [if_pos (by omega)]
  have h2 : step K 0 0 = if 0 < K then 1 else 0 := by
    unfold step; by_cases c : 0 < K
    · rw [if_pos (by omega), if_pos c]
    · rw [if_neg (by omega), if_neg c]
  simp_rw [h1, mul_one, h2]
  split_ifs <;> ring

lemma g_succ (K m : ℕ) :
    g K (m + 1) = e K (m + 1) + ∑ p ∈ antidiagonal m, e K p.1 * g (K - 1) p.2 := by
  unfold g
  rw [sum_range_succ']
  simp_rw [decomp]
  rw [sum_comm, add_comm]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← mul_sum, ← g_range (K - 1) p.2 (m + 1) (by omega)]
  rfl

lemma e_zero (K : ℕ) : e K 0 = 1 := rfl
lemma g_zero (K : ℕ) : g K 0 = 1 := by simp [g, f_zero]

open PowerSeries

noncomputable def EE (K : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (e K n : ℚ)
noncomputable def GG (K : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (g K n : ℚ)

lemma EE_pos (K : ℕ) (hK : 0 < K) : EE K = 1 + X * GG K := by
  ext n
  cases n with
  | zero => simp [EE, e_zero]
  | succ n =>
    have := e_succ K n
    rw [if_pos hK, add_zero] at this
    simp [EE, GG, coeff_succ_X_mul, this]

lemma EE_zero : EE 0 * (1 + X) = 1 + X * GG 0 := by
  ext n
  cases n with
  | zero => simp [EE, e_zero]
  | succ n =>
    have := e_succ 0 n
    rw [if_neg (lt_irrefl 0)] at this
    rw [mul_add, mul_one, mul_comm (EE 0) X]
    simp only [map_add, coeff_succ_X_mul, coeff_one, EE, GG, coeff_mk]
    rw [← this]
    simp

lemma GG_eq (K : ℕ) : GG K = EE K + X * (EE K * GG (K - 1)) := by
  ext n
  cases n with
  | zero => simp [EE, GG, e_zero, g_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul]
    simp only [EE, GG, coeff_mk]
    rw [g_succ]
    push_cast
    rfl

open OMA.S_oeis_a054394

noncomputable def B (p : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => ((n.choose p : ℕ) : ℚ)

lemma B_zero_mul : B 0 * (1 - X) = 1 := by
  ext n
  cases n with
  | zero => simp [B, mul_sub]
  | succ n => simp [B, mul_sub, coeff_succ_mul_X]

lemma B_succ_mul (p : ℕ) : B (p + 1) * (1 - X) = X * B p := by
  ext n
  cases n with
  | zero => simp [B, mul_sub]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_succ_X_mul]
    simp only [B, coeff_mk]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

lemma B_mul_pow (p : ℕ) : B p * (1 - X) ^ (p + 1) = X ^ p := by
  induction p with
  | zero => simpa using B_zero_mul
  | succ p ih =>
    calc B (p + 1) * (1 - X) ^ (p + 1 + 1) = (B (p + 1) * (1 - X)) * (1 - X) ^ (p + 1) := by ring
      _ = X ^ (p + 1) := by rw [B_succ_mul, mul_assoc, ih, pow_succ, mul_comm]

lemma one_sub_X_ne : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma hI : (1 - X : PowerSeries ℚ) * (1 - X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

noncomputable def S : PowerSeries ℚ := X ^ 2 * ((1 - X)⁻¹) ^ 2

lemma S_pow (d : ℕ) : S ^ d = (1 - X) * B (2 * d) := by
  apply mul_right_cancel₀ (pow_ne_zero (2 * d) one_sub_X_ne)
  have h1 : S ^ d * (1 - X) ^ (2 * d) = X ^ (2 * d) * ((1 - X) * (1 - X)⁻¹) ^ (2 * d) := by
    unfold S
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_pow (1 - X), mul_comm ((1 - X) ^ (2 * d))]
  have h2 : (1 - X) * B (2 * d) * (1 - X) ^ (2 * d) = B (2 * d) * (1 - X) ^ (2 * d + 1) := by
    ring
  rw [h1, h2, hI, one_pow, mul_one, B_mul_pow]

lemma hS : HasSubst S := HasSubst.of_constantCoeff_zero' (by simp [S])

lemma motzkin_range (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    motzkin n = ∑ k ∈ Finset.range N, n.choose (2 * k) * catalan k := by
  unfold motzkin
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro k _ hk
  simp only [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

lemma coeff_one_sub_mul_B (d n : ℕ) :
    coeff (n + 1) ((1 - X) * B (2 * d)) =
      ((n + 1).choose (2 * d) : ℚ) - (n.choose (2 * d) : ℚ) := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
  simp [B]

noncomputable def Cq : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries

lemma Cq_coeff (n : ℕ) : coeff n Cq = (catalan n : ℚ) := by
  simp [Cq]

lemma Cq_eq : Cq ^ 2 * X + 1 = Cq := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) PowerSeries.catalanSeries_sq_mul_X_add_one
  simpa [Cq] using h

lemma W_eq : Cq.subst S = (1 - X) * motzkinGF := by
  ext n
  rw [coeff_subst' hS]
  simp_rw [S_pow, Cq_coeff]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · cases n with
    | zero => simp [B, motzkinGF, motzkin]
    | succ n =>
      simp_rw [coeff_one_sub_mul_B]
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
      simp only [motzkinGF, coeff_mk]
      rw [motzkin_range (n + 1) (n + 2) (by omega), motzkin_range n (n + 2) (by omega)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_eq_mul]
      ring
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hd
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul]
      simp [B]
      right
      exact Nat.choose_eq_zero_of_lt (by omega)
    | succ n =>
      rw [coeff_one_sub_mul_B, Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]
      simp

lemma motz_quad : X ^ 2 * motzkinGF ^ 2 + (X - 1) * motzkinGF + 1 = 0 := by
  have h := congrArg (subst S) Cq_eq
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, W_eq] at h
  have h1 : subst S (1 : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by
    rw [← coe_substAlgHom hS, map_one]
  rw [h1] at h
  have h2 : (1 - X) ^ 2 * (X ^ 2 * motzkinGF ^ 2 + (X - 1) * motzkinGF + 1) = 0 := by
    unfold S at h
    linear_combination (1 - X) ^ 2 * h -
      (1 - X) ^ 2 * X ^ 2 * motzkinGF ^ 2 * (1 + (1 - X) * (1 - X)⁻¹) * hI
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 one_sub_X_ne)

lemma G0_quad : X ^ 2 * GG 0 ^ 2 + (X - 1) * GG 0 + 1 = 0 := by
  have h1 := EE_zero
  have h2 := GG_eq 0
  simp only [Nat.zero_sub] at h2
  linear_combination (-(1 + X * GG 0)) * h1 - (1 + X) * h2

lemma G0_eq : GG 0 = motzkinGF := by
  have h : (GG 0 - motzkinGF) * (X ^ 2 * (GG 0 + motzkinGF) + X - 1) = 0 := by
    linear_combination G0_quad - motz_quad
  have hne : (X ^ 2 * (GG 0 + motzkinGF) + X - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h'
    have := congrArg constantCoeff h'
    simp at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)

lemma chain (K : ℕ) (hK : 0 < K) :
    X * GG K = X * (1 + X * GG K) * (1 + X * GG (K - 1)) := by
  have h1 := EE_pos K hK
  have h2 := GG_eq K
  rw [h1] at h2
  linear_combination X * h2

end A054394Aux

open PowerSeries A054394Aux in
open OMA.S_oeis_a054394 in
theorem OMA.solution : type_of% @OMA.S_oeis_a054394.main := by
  intro z
  have hA : (PowerSeries.mk fun n => (a n : ℚ)) = 1 + X * GG 6 := by
    rw [← EE_pos 6 (by norm_num)]
    ext n
    simp [EE, a_eq, e]
  have hz : z = X * GG 0 := by rw [G0_eq]
  have hq : X * z ^ 2 - (1 - X) * z + X = 0 := by
    rw [hz]; linear_combination X * G0_quad
  have c1 := chain 1 (by norm_num)
  have c2 := chain 2 (by norm_num)
  have c3 := chain 3 (by norm_num)
  have c4 := chain 4 (by norm_num)
  have c5 := chain 5 (by norm_num)
  have c6 := chain 6 (by norm_num)
  simp only [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
    show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl,
    show (5 : ℕ) - 1 = 4 from rfl, show (6 : ℕ) - 1 = 5 from rfl] at c1 c2 c3 c4 c5 c6
  rw [← hz] at c1
  set w1 := X * GG 1
  set w2 := X * GG 2
  set w3 := X * GG 3
  set w4 := X * GG 4
  set w5 := X * GG 5
  set w6 := X * GG 6
  rw [hA]
  have d1 : w1 * (-X * z - X + 1) = X * z + X := by
    linear_combination c1
  have d2 : w2 * (-X * z - 2 * X + 1) = X := by
    linear_combination (-X * z - X + 1) * c2 + X * (w2 + 1) * d1
  have d3 : w3 * (X ^ 2 * z + X ^ 2 - X * z - 3 * X + 1) = -X ^ 2 * z - X ^ 2 + X := by
    linear_combination (-X * z - 2 * X + 1) * c3 + X * (w3 + 1) * d2
  have d4 : w4 * (2 * X ^ 2 * z + 3 * X ^ 2 - X * z - 4 * X + 1) = -X ^ 2 * z - 2 * X ^ 2 + X := by
    linear_combination (X ^ 2 * z + X ^ 2 - X * z - 3 * X + 1) * c4 + X * (w4 + 1) * d3
  have d5 : w5 * (-X ^ 3 * z - X ^ 3 + 3 * X ^ 2 * z + 6 * X ^ 2 - X * z - 5 * X + 1) =
      X ^ 3 * z + X ^ 3 - X ^ 2 * z - 3 * X ^ 2 + X := by
    linear_combination (2 * X ^ 2 * z + 3 * X ^ 2 - X * z - 4 * X + 1) * c5 + X * (w5 + 1) * d4
  have d6 : w6 * (-3 * X ^ 3 * z - 4 * X ^ 3 + 4 * X ^ 2 * z + 10 * X ^ 2 - X * z - 6 * X + 1) =
      2 * X ^ 3 * z + 3 * X ^ 3 - X ^ 2 * z - 4 * X ^ 2 + X := by
    linear_combination (-X ^ 3 * z - X ^ 3 + 3 * X ^ 2 * z + 6 * X ^ 2 - X * z - 5 * X + 1) * c6 +
      X * (w6 + 1) * d5
  have hQ : (-3 * X ^ 3 * z - 4 * X ^ 3 + 4 * X ^ 2 * z + 10 * X ^ 2 - X * z - 6 * X + 1 :
      PowerSeries ℚ) ≠ 0 := by
    intro h'
    have := congrArg constantCoeff h'
    simp at this
  apply mul_left_cancel₀ hQ
  linear_combination (1 - 3 * z + 3 * z ^ 2 - 3 * z ^ 3 + 2 * z ^ 4 - z ^ 5) * d6 +
    (-2 * X ^ 2 * z ^ 4 + X ^ 2 * z ^ 2 - 6 * X ^ 2 * z + 3 * X ^ 2 + X * z ^ 4 + 3 * X * z ^ 3 -
      3 * X * z ^ 2 + 8 * X * z - 4 * X - z ^ 3 + z ^ 2 - 2 * z + 1) * hq


-- The statement statements/oeis-a054394.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
