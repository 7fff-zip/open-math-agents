import OMAStatements.S_oeis_a117414
import Mathlib

namespace OMA.S_oeis_a117414

open PowerSeries

/-- A000680(n) = (2n)!/2^n. -/
def B (n : ℕ) : ℚ := (2 * n).factorial / 2 ^ n

/-- E(-z) = Sum_{n>=0} (-z)^n/A000680(n), a power series in z. -/
def Eneg : PowerSeries ℚ := PowerSeries.mk fun n => (-1) ^ n / B n

/-- E((u-1)z), a power series in z over polynomials in u. -/
noncomputable def Eu : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m => Polynomial.C (1 / B m) * (Polynomial.X - 1) ^ m

/-- The generating function E((u-1)z)/E(-z). -/
noncomputable def G : PowerSeries (Polynomial ℚ) := Eu * PowerSeries.map Polynomial.C Eneg⁻¹

/-- The triangle of the generating function: A000680(n) times the coefficient of u^k z^n. -/
noncomputable def Tg (n k : ℕ) : ℚ := B n * (PowerSeries.coeff n G).coeff k

/-- Substitution z = x^2/2. -/
noncomputable def Phi : PowerSeries ℚ →+* PowerSeries ℚ :=
  (PowerSeries.expand 2 (by norm_num) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.comp
    (PowerSeries.rescale (1 / 2 : ℚ))

lemma coeff_Phi_even (f : PowerSeries ℚ) (n : ℕ) :
    coeff (2 * n) (Phi f) = (1 / 2 : ℚ) ^ n * coeff n f := by
  simp [Phi, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]

lemma coeff_Phi_odd (f : PowerSeries ℚ) (n : ℕ) : coeff (2 * n + 1) (Phi f) = 0 := by
  have h : ¬ 2 ∣ 2 * n + 1 := by omega
  simp [Phi, PowerSeries.coeff_expand_of_not_dvd _ _ _ h]

lemma B_pos (n : ℕ) : B n ≠ 0 := by
  unfold B
  positivity

lemma transport (f : PowerSeries ℚ) (n : ℕ) :
    B n * coeff n f = (2 * n).factorial * coeff (2 * n) (Phi f) := by
  rw [coeff_Phi_even]
  simp only [B, one_div, inv_pow]
  field_simp

lemma not_even_odd (i : ℕ) : ¬ Even (2 * i + 1) := by
  intro h
  rcases h with ⟨r, hr⟩
  omega

lemma coeff_cos_even (i : ℕ) :
    coeff (2 * i) (PowerSeries.cos ℚ) = (-1) ^ i / ((2 * i).factorial : ℚ) := by
  have h2 : 2 * i / 2 = i := by omega
  simp [PowerSeries.cos, h2]

lemma coeff_cos_odd (i : ℕ) : coeff (2 * i + 1) (PowerSeries.cos ℚ) = 0 := by
  simp [PowerSeries.cos]

lemma coeff_sin_even (i : ℕ) : coeff (2 * i) (PowerSeries.sin ℚ) = 0 := by
  simp [PowerSeries.sin]

lemma coeff_sin_odd (i : ℕ) :
    coeff (2 * i + 1) (PowerSeries.sin ℚ) = (-1) ^ i / ((2 * i + 1).factorial : ℚ) := by
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [PowerSeries.sin, h2]

lemma Phi_Eneg : Phi Eneg = PowerSeries.cos ℚ := by
  ext m
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [coeff_Phi_even, coeff_cos_even]
    simp only [Eneg, coeff_mk, B, one_div, inv_pow]
    field_simp
  · rw [coeff_Phi_odd, coeff_cos_odd]

lemma Phi_inv : Phi Eneg⁻¹ = sec := by
  have hE : constantCoeff Eneg ≠ 0 := by
    simp [Eneg, B]
  have hc : constantCoeff (PowerSeries.cos ℚ) ≠ 0 := by
    simp [PowerSeries.cos]
  unfold sec
  calc Phi Eneg⁻¹ = Phi Eneg⁻¹ * (PowerSeries.cos ℚ * (PowerSeries.cos ℚ)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
    _ = (Phi Eneg⁻¹ * Phi Eneg) * (PowerSeries.cos ℚ)⁻¹ := by rw [Phi_Eneg, mul_assoc]
    _ = (PowerSeries.cos ℚ)⁻¹ := by
        rw [← map_mul, PowerSeries.inv_mul_cancel _ hE, map_one, one_mul]

/-- The coefficient of u^k in E((u-1)z). -/
noncomputable def H (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (-1) ^ (i - k) * (i.choose k : ℚ) / B i

lemma Tg_eq (n k : ℕ) : Tg n k = B n * coeff n (H k * Eneg⁻¹) := by
  unfold Tg G
  rw [coeff_mul, coeff_mul, Polynomial.finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have hX : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [coeff_map, Polynomial.coeff_mul_C]
  simp only [Eu, H, coeff_mk]
  rw [Polynomial.coeff_C_mul, hX, Polynomial.coeff_X_add_C_pow]
  ring

lemma Phi_H1 : Phi (H 1) = C (1 / 2 : ℚ) * (X * PowerSeries.sin ℚ) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [coeff_Phi_even, coeff_C_mul]
    cases i with
    | zero => simp [H]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_succ_X_mul, coeff_sin_odd]
      simp only [H, coeff_mk, B, Nat.add_sub_cancel, Nat.choose_one_right, one_div, inv_pow]
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  · rw [coeff_Phi_odd, coeff_C_mul, coeff_succ_X_mul, coeff_sin_even, mul_zero]

lemma Phi_H2 :
    Phi (H 2) = C (1 / 8 : ℚ) * (X * PowerSeries.sin ℚ - X ^ 2 * PowerSeries.cos ℚ) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [coeff_Phi_even, coeff_C_mul, map_sub]
    rcases i with _ | _ | j
    · simp [H, coeff_X_pow_mul']
    · have e1 : coeff 2 (X * PowerSeries.sin ℚ) = coeff 1 (PowerSeries.sin ℚ) :=
        coeff_succ_X_mul 1 _
      have e2 : coeff 2 (X ^ 2 * PowerSeries.cos ℚ) = coeff 0 (PowerSeries.cos ℚ) :=
        coeff_X_pow_mul _ 2 0
      show (1 / 2 : ℚ) ^ 1 * coeff 1 (H 2) =
        1 / 8 * (coeff 2 (X * PowerSeries.sin ℚ) - coeff 2 (X ^ 2 * PowerSeries.cos ℚ))
      rw [e1, e2]
      simp [H, PowerSeries.sin, PowerSeries.cos]
    · have f1 : (2 * (j + 1) + 1).factorial = (2 * (j + 1) + 1) * (2 * (j + 1)).factorial :=
        Nat.factorial_succ _
      have f2 : (2 * (j + 1 + 1)).factorial =
          (2 * (j + 1) + 2) * ((2 * (j + 1) + 1) * (2 * (j + 1)).factorial) := by
        rw [show 2 * (j + 1 + 1) = (2 * (j + 1) + 1) + 1 by ring, Nat.factorial_succ,
          Nat.factorial_succ]
      have e : j + 1 + 1 - 2 = j := by omega
      have hF : ((2 * (j + 1)).factorial : ℚ) ≠ 0 := by positivity
      have e1 : coeff (2 * (j + 1 + 1)) (X * PowerSeries.sin ℚ) =
          coeff (2 * (j + 1) + 1) (PowerSeries.sin ℚ) := coeff_succ_X_mul _ _
      have e2 : coeff (2 * (j + 1 + 1)) (X ^ 2 * PowerSeries.cos ℚ) =
          coeff (2 * (j + 1)) (PowerSeries.cos ℚ) := coeff_X_pow_mul _ 2 _
      rw [e1, e2, coeff_sin_odd, coeff_cos_even]
      simp only [H, coeff_mk, B, one_div, inv_pow]
      rw [f1, f2, e, Nat.cast_choose_two]
      push_cast
      field_simp
      ring
  · rw [coeff_Phi_odd, coeff_C_mul, map_sub, coeff_succ_X_mul, coeff_sin_even]
    cases i with
    | zero => simp [coeff_X_pow_mul']
    | succ j =>
      have e2 : coeff (2 * (j + 1) + 1) (X ^ 2 * PowerSeries.cos ℚ) =
          coeff (2 * j + 1) (PowerSeries.cos ℚ) := coeff_X_pow_mul _ 2 _
      rw [e2, coeff_cos_odd]
      simp

lemma sum_binom (i n : ℕ) (h : i ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (i - k) * (i.choose k : ℚ) =
      if i = 0 then 1 else 0 := by
  have h1 : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (i - k) * (i.choose k : ℚ) =
      ∑ k ∈ Finset.range (i + 1), (-1 : ℚ) ^ (i - k) * (i.choose k : ℚ) := by
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x _ hx
      simp only [Finset.mem_range, not_lt] at hx
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [h1]
  have h2 := add_pow (1 : ℚ) (-1) i
  simp only [one_pow, one_mul] at h2
  rw [← h2]
  split_ifs with h0
  · subst h0
    simp
  · simp [h0]

lemma row_sum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), Tg n k = B n * coeff n Eneg⁻¹ := by
  simp_rw [Tg_eq, coeff_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ k ∈ Finset.range (n + 1), coeff p.1 (H k) * coeff p.2 Eneg⁻¹ =
        if p.1 = 0 then coeff p.2 Eneg⁻¹ else 0 := by
    intro p hp
    have hle : p.1 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [← Finset.sum_mul]
    simp only [H, coeff_mk]
    rw [← Finset.sum_div, sum_binom p.1 n hle]
    split_ifs with h0
    · rw [h0]
      simp [B]
    · simp
  rw [Finset.sum_congr rfl key, Finset.sum_eq_single (0, n)]
  · simp
  · intro p hp hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by show p.2 = n; omega))
    simp [hp1]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h


lemma Eneg_const : constantCoeff Eneg ≠ 0 := by
  simp [Eneg, B]

/-- Row polynomial of the generating-function triangle. -/
noncomputable def P (a : ℕ) : Polynomial ℚ := Polynomial.C (B a) * coeff a G

lemma Tg_coeff (a j : ℕ) : Tg a j = (P a).coeff j := by
  unfold Tg P
  rw [Polynomial.coeff_C_mul]

lemma B_ratio (a b : ℕ) :
    B (a + b) * ((-1) ^ b / B b) = (-1) ^ b * ((2 * (a + b)).choose (2 * b) : ℚ) * B a := by
  have hc : ((2 * a + 2 * b).factorial : ℚ) =
      ((2 * a + 2 * b).choose (2 * b) : ℚ) * (2 * a).factorial * (2 * b).factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial (2 * a) (2 * b)).symm
  have ha : ((2 * a).factorial : ℚ) ≠ 0 := by positivity
  have hb : ((2 * b).factorial : ℚ) ≠ 0 := by positivity
  unfold B
  rw [show 2 * (a + b) = 2 * a + 2 * b by ring, hc, pow_add]
  field_simp

lemma conv (j : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
      Polynomial.C ((-1) ^ p.2 * ((2 * j).choose (2 * p.2) : ℚ)) * P p.1 =
        (Polynomial.X - 1) ^ j := by
  have hG : G * PowerSeries.map Polynomial.C Eneg = Eu := by
    unfold G
    rw [mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ Eneg_const, map_one, mul_one]
  have h := congrArg (coeff j) hG
  rw [coeff_mul] at h
  simp only [Eu, coeff_mk, coeff_map, Eneg] at h
  have h' := congrArg (fun q => Polynomial.C (B j) * q) h
  rw [← mul_assoc, ← map_mul, mul_one_div_cancel (B_pos j), map_one, one_mul, Finset.mul_sum] at h'
  rw [← h']
  apply Finset.sum_congr rfl
  intro p hp
  have hj := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hr := B_ratio p.1 p.2
  unfold P
  rw [← hj]
  have key : Polynomial.C (B (p.1 + p.2)) * (coeff p.1 G * Polynomial.C ((-1) ^ p.2 / B p.2)) =
      Polynomial.C (B (p.1 + p.2) * ((-1) ^ p.2 / B p.2)) * coeff p.1 G := by
    rw [map_mul]
    ring
  rw [key, hr]
  simp only [map_mul]
  ring

lemma sign_choose (j a : ℕ) :
    (-1 : ℚ) ^ (j - a) * ((2 * j).choose (2 * a) : ℚ) =
      (-1) ^ a * ((-1) ^ j * ((2 * j).choose (2 * a) : ℚ)) := by
  rcases le_or_gt a j with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, j = a + d := ⟨j - a, by omega⟩
    have e : a + d - a = d := by omega
    have e2 : (-1 : ℚ) ^ a * (-1) ^ (a + d) = (-1) ^ d := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [e, ← mul_assoc, e2]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma conv2 (j n : ℕ) (hj : j ≤ n) :
    ∑ a ∈ Finset.range (n + 1),
      Polynomial.C ((-1) ^ (j - a) * ((2 * j).choose (2 * a) : ℚ)) * P a =
        (Polynomial.X - 1) ^ j := by
  rw [← conv j, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  have h1 : ∑ a ∈ Finset.range (j + 1),
      Polynomial.C ((-1 : ℚ) ^ (j - a) * ((2 * j).choose (2 * (j - a)) : ℚ)) * P a =
      ∑ a ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j - a) * ((2 * j).choose (2 * a) : ℚ)) * P a := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ≤ j := by
      have := Finset.mem_range.mp ha
      omega
    rw [Nat.choose_symm_of_eq_add (show 2 * j = 2 * (j - a) + 2 * a by omega)]
  rw [h1]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range, not_lt] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma binom_id (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℚ) ^ m * ((2 * m).choose (2 * k) : ℚ) * (n.choose m : ℚ) =
      (-1) ^ n * (if n ≤ 2 * k then 2 ^ (n - (2 * k - n)) * (n.choose (2 * k - n) : ℚ) else 0) := by
  have h1 : (-(1 + Polynomial.X : Polynomial ℚ) ^ 2 + 1) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        (-(1 + Polynomial.X : Polynomial ℚ) ^ 2) ^ m * 1 ^ (n - m) * (n.choose m : Polynomial ℚ) :=
    add_pow _ _ _
  have h2 : (-(1 + Polynomial.X : Polynomial ℚ) ^ 2 + 1) ^ n =
      Polynomial.C ((-1) ^ n) * (Polynomial.X ^ n * (Polynomial.X + Polynomial.C 2) ^ n) := by
    have e : (-(1 + Polynomial.X : Polynomial ℚ) ^ 2 + 1) =
        Polynomial.C (-1) * (Polynomial.X * (Polynomial.X + Polynomial.C 2)) := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [e, mul_pow, mul_pow, ← map_pow]
  have ht : ∀ m : ℕ,
      ((-(1 + Polynomial.X : Polynomial ℚ) ^ 2) ^ m * 1 ^ (n - m) *
        (n.choose m : Polynomial ℚ)).coeff (2 * k) =
        (-1 : ℚ) ^ m * ((2 * m).choose (2 * k) : ℚ) * (n.choose m : ℚ) := by
    intro m
    have e : (-(1 + Polynomial.X : Polynomial ℚ) ^ 2) ^ m * 1 ^ (n - m) *
        (n.choose m : Polynomial ℚ) =
        Polynomial.C ((-1 : ℚ) ^ m * (n.choose m : ℚ)) * (1 + Polynomial.X) ^ (2 * m) := by
      rw [neg_pow, ← pow_mul, one_pow, mul_one]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [e, Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
    ring
  have h3 : (∑ m ∈ Finset.range (n + 1),
      (-(1 + Polynomial.X : Polynomial ℚ) ^ 2) ^ m * 1 ^ (n - m) *
        (n.choose m : Polynomial ℚ)).coeff (2 * k) =
      (Polynomial.C ((-1 : ℚ) ^ n) *
        (Polynomial.X ^ n * (Polynomial.X + Polynomial.C 2) ^ n)).coeff (2 * k) := by
    rw [← h1, h2]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl (fun m _ => ht m), Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_add_C_pow] at h3
  exact h3

lemma M_eq (n k : ℕ) (hk : k ≤ n) :
    A117411 n k = (-1) ^ k *
      ∑ m ∈ Finset.range (n + 1), (-1 : ℚ) ^ m * ((2 * m).choose (2 * k) : ℚ) * (n.choose m : ℚ) := by
  rw [binom_id]
  unfold A117411
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  have e : k + d - k = d := by omega
  rw [e]
  split_ifs with h
  · have e1 : k + d - (2 * k - (k + d)) = 2 * d := by omega
    have e2 : (k + d).choose (2 * k - (k + d)) = (k + d).choose (2 * d) :=
      Nat.choose_symm_of_eq_add (by omega)
    have e3 : (-1 : ℚ) ^ k * (-1) ^ (k + d) = (-1) ^ d := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have e4 : (-4 : ℚ) ^ d = (-1) ^ d * 2 ^ (2 * d) := by
      rw [pow_mul, ← mul_pow]
      norm_num
    rw [e1, e2, e4, ← mul_assoc, e3]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma main_identity (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), Polynomial.C (A117411 n a) * P a = Polynomial.X ^ n := by
  have h1 : (Polynomial.X : Polynomial ℚ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Polynomial.X - 1 : Polynomial ℚ) ^ j * 1 ^ (n - j) * (n.choose j : Polynomial ℚ) := by
    rw [← add_pow]
    simp
  rw [h1]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.X - 1 : Polynomial ℚ) ^ j * 1 ^ (n - j) * (n.choose j : Polynomial ℚ) =
        ∑ a ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℚ) ^ a * ((-1) ^ j * ((2 * j).choose (2 * a) : ℚ) * (n.choose j : ℚ))) *
            P a := by
    intro j hj
    have hj' : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    rw [← conv2 j n hj', one_pow, mul_one, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [sign_choose]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ n := by
    have := Finset.mem_range.mp ha
    omega
  rw [M_eq n a ha', ← Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [map_sum]

lemma gf_inverse : IsInverse Tg := by
  intro n j
  have h := congrArg (fun p => Polynomial.coeff p j) (main_identity n)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
  rw [Finset.sum_congr rfl (fun a _ => by rw [Tg_coeff]), h]
  simp only [eq_comm]

lemma inv_unique (T T' : ℕ → ℕ → ℚ) (h : IsInverse T) (h' : IsInverse T') :
    ∀ n j, T n j = T' n j := by
  intro n j
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e := (h n j).trans (h' n j).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have hd : A117411 n n = 1 := by simp [A117411]
    rw [hd, one_mul, one_mul] at e
    have hs : ∑ k ∈ Finset.range n, A117411 n k * T k j =
        ∑ k ∈ Finset.range n, A117411 n k * T' k j :=
      Finset.sum_congr rfl (fun k hk => by rw [ih k (Finset.mem_range.mp hk)])
    linarith

end OMA.S_oeis_a117414

theorem OMA.solution : type_of% @OMA.S_oeis_a117414.main := by
  open OMA.S_oeis_a117414 PowerSeries in
  refine ⟨⟨Tg, gf_inverse⟩, ?_⟩
  intro T hT
  have hTg : T = Tg := by
    funext n j
    exact inv_unique T Tg hT gf_inverse n j
  subst hTg
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [row_sum, transport, Phi_inv]
    rfl
  · intro n
    rw [Tg_eq, transport, map_mul, Phi_H1, Phi_inv]
    have htan : C (1 / 2 : ℚ) * (X * PowerSeries.sin ℚ) * sec = C (1 / 2 : ℚ) * (X * tan) := by
      unfold tan
      ring
    rw [htan, coeff_C_mul]
    cases n with
    | zero => simp [A024255]
    | succ m =>
      have hsec : coeff (2 * m + 1) sec = 0 := by
        rw [← Phi_inv]
        exact coeff_Phi_odd _ _
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul, A024255,
        if_neg (Nat.succ_ne_zero m), A000111, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        map_add, hsec, zero_add, Nat.factorial_succ]
      push_cast
      ring
  · intro n
    rw [Tg_eq, transport, map_mul, Phi_H2, Phi_inv]
    have hc : constantCoeff (PowerSeries.cos ℚ) ≠ 0 := by
      simp [PowerSeries.cos]
    have h : C (1 / 8 : ℚ) * (X * PowerSeries.sin ℚ - X ^ 2 * PowerSeries.cos ℚ) * sec =
        C (1 / 8 : ℚ) * (X * tan - X ^ 2) := by
      unfold tan sec
      rw [mul_assoc, sub_mul, mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
    rw [h]
    rfl
