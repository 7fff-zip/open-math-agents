import OMAStatements.S_oeis_a195204

namespace OMA.A195204Aux
open OMA.S_oeis_a195204 PowerSeries

/-- weighted Dyck-prefix tableau -/
def T (x : ℚ) : ℕ → ℕ → ℚ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, 0 => a x 1 * T x m 1
  | m + 1, h + 1 => T x m h + a x (h + 2) * T x m (h + 2)

lemma T_zero_of_lt (x : ℚ) : ∀ m h, m < h → T x m h = 0 := by
  intro m
  induction m with
  | zero => intro h hh; simp [T]; omega
  | succ m ih =>
    intro h hh
    cases h with
    | zero => omega
    | succ h => simp only [T]; rw [ih h (by omega), ih (h+2) (by omega)]; ring

lemma T_diag (x : ℚ) : ∀ h, T x h h = 1 := by
  intro h
  induction h with
  | zero => simp [T]
  | succ h ih => simp only [T]; rw [ih, T_zero_of_lt x h (h+2) (by omega)]; ring

/-- column series, F' 0 = 1 and F' (h+1) = sum_n T(2n+h,h) z^n -/
noncomputable def Fp (x : ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | h + 1 => PowerSeries.mk (fun n => T x (2 * n + h) h)

lemma Fp_const (x : ℚ) (h : ℕ) : constantCoeff (Fp x h) = 1 := by
  cases h with
  | zero => simp [Fp]
  | succ h =>
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [Fp, T_diag]

lemma three_term (x : ℚ) (j : ℕ) :
    Fp x j = Fp x (j + 1) - C (a x (j + 1)) * X * Fp x (j + 2) := by
  ext n
  cases j with
  | zero =>
    cases n with
    | zero => simp [Fp, T]
    | succ n =>
      simp only [Fp, map_sub, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      have : 2 * (n + 1) + 0 = (2 * n + 1) + 1 := by ring
      rw [this]; simp only [T]
      have : 2 * n + 1 = 2 * n + 1 := rfl
      simp [coeff_one]
  | succ j =>
    cases n with
    | zero =>
      simp only [Fp, map_sub, coeff_mk, mul_assoc, coeff_C_mul, coeff_zero_X_mul]
      have : 2 * 0 + (j + 1) = j + 1 := by ring
      rw [this]
      simp only [T]
      rw [T_zero_of_lt x j (j+2) (by omega)]
      simp
    | succ n =>
      simp only [Fp, map_sub, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      have e1 : 2 * (n + 1) + (j + 1) = (2 * n + j + 2) + 1 := by ring
      have e2 : 2 * n + (j + 2) = 2 * n + j + 2 := by ring
      rw [e1, e2]
      simp only [T]
      have e3 : 2 * (n + 1) + j = 2 * n + j + 2 := by ring
      rw [e3]; ring

noncomputable def G (x : ℚ) (k : ℕ) : PowerSeries ℚ := Fp x k * (Fp x (k - 1))⁻¹

lemma G_eq (x : ℚ) (j : ℕ) :
    G x (j + 1) = (1 - C (a x (j + 1)) * X * G x (j + 2))⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  · have h1 := PowerSeries.mul_inv_cancel (Fp x j) (by rw [Fp_const]; norm_num)
    have h2 := PowerSeries.mul_inv_cancel (Fp x (j + 1)) (by rw [Fp_const]; norm_num)
    simp only [G, Nat.add_sub_cancel]
    have h3 := three_term x j
    calc Fp x (j + 1) * (Fp x j)⁻¹ * (1 - C (a x (j + 1)) * X * (Fp x (j + 2) * (Fp x (j + 1))⁻¹))
        = (Fp x (j + 1) - C (a x (j + 1)) * X * Fp x (j + 2) * (Fp x (j + 1) * (Fp x (j + 1))⁻¹))
          * (Fp x j)⁻¹ := by ring
      _ = 1 := by rw [h2, mul_one, ← h3, mul_comm, PowerSeries.inv_mul_cancel _ (by rw [Fp_const]; norm_num)]

lemma inv_congr {m : ℕ} {A B : PowerSeries ℚ} (hA : constantCoeff A ≠ 0)
    (hB : constantCoeff B ≠ 0) (h : X ^ m ∣ A - B) : X ^ m ∣ A⁻¹ - B⁻¹ := by
  have : A⁻¹ - B⁻¹ = A⁻¹ * B⁻¹ * (B - A) := by
    rw [mul_sub, mul_assoc, PowerSeries.inv_mul_cancel _ hB, mul_comm A⁻¹ B⁻¹, mul_assoc,
      PowerSeries.inv_mul_cancel _ hA]; ring
  rw [this]
  exact Dvd.dvd.mul_left (by rw [← neg_sub]; exact (dvd_neg).2 h) _

lemma trunc (x : ℚ) : ∀ m j, X ^ m ∣ cf x m (j + 1) - G x (j + 1) := by
  intro m
  induction m with
  | zero => intro j; simp
  | succ m ih =>
    intro j
    simp only [cf]
    rw [G_eq]
    apply inv_congr
    · simp
    · simp
    · have := ih (j + 1)
      have e : (1 - C (a x (j + 1)) * X * cf x m (j + 1 + 1)) -
          (1 - C (a x (j + 1)) * X * G x (j + 2)) =
          - (C (a x (j + 1)) * X * (cf x m (j + 1 + 1) - G x (j + 1 + 1))) := by ring
      rw [e, dvd_neg, pow_succ, mul_comm (C _) X, mul_assoc]
      rw [mul_comm (X ^ m) X]
      exact mul_dvd_mul_left X (Dvd.dvd.mul_left this _)

lemma coeff_cf (x : ℚ) (n : ℕ) : coeff n (cf x (n + 1) 1) = T x (2 * n) 0 := by
  have h := trunc x (n + 1) 0
  rw [X_pow_dvd_iff] at h
  have := h n (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this]
  simp [G, Fp]


/-- forward differences -/
def D : ℕ → (ℚ → ℚ) → ℚ → ℚ
  | 0, f, y => f y
  | k + 1, f, y => D k f (y + 1) - D k f y

lemma D_shift (k : ℕ) (f : ℚ → ℚ) (y : ℚ) : D k f (y + 1) = D k f y + D (k + 1) f y := by
  simp only [D]; ring

lemma D_op (f : ℚ → ℚ) : ∀ k : ℕ, ∀ y : ℚ,
    D k (fun t => t * (f t + f (t + 1))) y =
      2 * k * D (k - 1) f y + (2 * y + 3 * k) * D k f y + (y + k) * D (k + 1) f y := by
  intro k
  induction k with
  | zero => intro y; simp only [D]; push_cast; ring
  | succ k ih =>
    intro y
    rw [D, ih (y + 1), ih y]
    rcases k with _ | k
    · simp only [Nat.zero_sub, zero_add, Nat.sub_self, D]; push_cast; ring
    · simp only [Nat.add_sub_cancel]
      rw [D_shift (k) f y, D_shift (k + 1) f y, D_shift (k + 1 + 1) f y]
      push_cast; ring

lemma D_one (k : ℕ) (y : ℚ) : D k (P 0) y = if k = 0 then 1 else 0 := by
  induction k generalizing y with
  | zero => simp [D, P]
  | succ k ih => simp only [D, ih]; simp

lemma a_odd (x : ℚ) (k : ℕ) : a x (2 * k + 1) = 2 * (x + k) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  simp [a, h1]

lemma a_even (x : ℚ) (k : ℕ) : a x (2 * k + 2) = k + 1 := by
  have h1 : (2 * k + 2) % 2 = 0 := by omega
  simp [a, h1]

lemma T_odd (x : ℚ) (n k : ℕ) :
    T x (2 * n + 1) (2 * k + 1) = T x (2 * n) (2 * k) + (k + 1) * T x (2 * n) (2 * k + 2) := by
  simp only [T]; rw [a_even]

lemma T_even (x : ℚ) (n : ℕ) :
    T x (2 * (n + 1)) 0 = 2 * x * T x (2 * n + 1) 1 := by
  have e : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  rw [e]; simp only [T]
  have := a_odd x 0
  simp at this; rw [this]

lemma T_even' (x : ℚ) (n k : ℕ) :
    T x (2 * (n + 1)) (2 * (k + 1)) =
      T x (2 * n + 1) (2 * k + 1) + 2 * (x + (k + 1 : ℕ)) * T x (2 * n + 1) (2 * (k + 1) + 1) := by
  have e : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
  have e2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [e, e2]; simp only [T]
  have := a_odd x (k + 1)
  rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, this]

lemma T_formula (x : ℚ) : ∀ n k : ℕ,
    T x (2 * n) (2 * k) = D k (P n) x / (2 ^ k * (k.factorial : ℚ)) := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [D_one]
    rcases k with _ | k
    · simp [T]
    · simp [T]
  | succ n ih =>
    intro k
    have hP : P (n + 1) = fun t => t * (P n t + P n (t + 1)) := by funext t; rfl
    rw [hP, D_op]
    rcases k with _ | k
    · rw [T_even, show (1 : ℕ) = 2 * 0 + 1 by rfl, T_odd, ih 0,
        show 2 * 0 + 2 = 2 * 1 by rfl, ih 1]
      simp
      ring
    · rw [T_even', T_odd, show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 by rfl, T_odd,
        show 2 * k + 2 = 2 * (k + 1) by ring, show 2 * (k + 1) + 2 = 2 * (k + 2) by ring,
        ih k, ih (k + 1), ih (k + 2)]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
      ring

end OMA.A195204Aux

open OMA.S_oeis_a195204 in
theorem OMA.solution : type_of% @OMA.S_oeis_a195204.main := by
  intro x n
  rw [OMA.A195204Aux.coeff_cf, show (0 : ℕ) = 2 * 0 by rfl, OMA.A195204Aux.T_formula]
  simp [OMA.A195204Aux.D]

-- The statement statements/oeis-a195204.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
