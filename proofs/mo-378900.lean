import OMAStatements.S_mo_378900
import Mathlib

namespace OMA.P_mo_378900

open PowerSeries

lemma s_eq (n : ℕ) : ∀ k : ℕ, OMA.S_mo_378900.s n k = (-1) ^ (n + k) * (Nat.stirlingFirst n k : ℤ) := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [OMA.S_mo_378900.s]
    | succ k => simp [OMA.S_mo_378900.s]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [OMA.S_mo_378900.s]
    | succ k =>
      simp only [OMA.S_mo_378900.s, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

lemma abs_s (n k : ℕ) : (|OMA.S_mo_378900.s n k| : ℝ) = (Nat.stirlingFirst n k : ℝ) := by
  rw [s_eq]
  have : |((-1 : ℤ) ^ (n + k) * (Nat.stirlingFirst n k : ℤ))| = (Nat.stirlingFirst n k : ℤ) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [← Int.cast_abs, this]
  simp

noncomputable def Cs (k : ℕ) : ℝ⟦X⟧ := PowerSeries.mk fun n => (Nat.stirlingFirst n k : ℝ) / n.factorial

noncomputable def Ls : ℝ⟦X⟧ := PowerSeries.mk fun n => (n : ℝ)⁻¹

lemma coeff_one_sub_X_mul (f : ℝ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * f) = coeff (n + 1) f - coeff n f := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

lemma coeff_one_sub_X_mul_zero (f : ℝ⟦X⟧) :
    coeff 0 ((1 - X) * f) = coeff 0 f := by
  rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero]

lemma dC (k : ℕ) : (1 - X) * d⁄dX ℝ (Cs (k + 1)) = Cs k := by
  ext n
  cases n with
  | zero =>
    rw [coeff_one_sub_X_mul_zero, coeff_derivative]
    simp [Cs, Nat.stirlingFirst_succ_succ]
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_derivative, coeff_derivative]
    simp only [Cs, coeff_mk]
    rw [Nat.stirlingFirst_succ_succ (n + 1) k]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

lemma dL : (1 - X) * d⁄dX ℝ Ls = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_one_sub_X_mul_zero, coeff_derivative]
    simp [Ls]
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_derivative, coeff_derivative]
    simp only [Ls, coeff_mk, coeff_one]
    push_cast
    field_simp
    simp

lemma C_zero : Cs 0 = 1 := by
  ext n
  cases n with
  | zero => simp [Cs]
  | succ n => simp [Cs]

lemma one_sub_X_ne : (1 - X : ℝ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

lemma key (k : ℕ) : ((k : ℝ⟦X⟧) + 1) * Cs (k + 1) = Ls * Cs k := by
  induction k with
  | zero =>
    rw [C_zero]
    simp only [Nat.cast_zero, zero_add, one_mul, mul_one]
    apply derivative.ext
    · apply mul_left_cancel₀ one_sub_X_ne
      rw [dC, dL, C_zero]
    · simp [Cs, Ls]
  | succ k ih =>
    apply derivative.ext
    · apply mul_left_cancel₀ one_sub_X_ne
      have h1 : d⁄dX ℝ (((↑(k + 1) : ℝ⟦X⟧) + 1) * Cs (k + 1 + 1)) =
          ((↑(k + 1) : ℝ⟦X⟧) + 1) * d⁄dX ℝ (Cs (k + 1 + 1)) := by
        rw [Derivation.leibniz]
        simp
      have h2 : d⁄dX ℝ (Ls * Cs (k + 1)) = Ls * d⁄dX ℝ (Cs (k + 1)) + Cs (k + 1) * d⁄dX ℝ Ls := by
        rw [Derivation.leibniz]
        simp [smul_eq_mul]
      rw [h1, h2]
      have e1 : (1 - X) * (((↑(k + 1) : ℝ⟦X⟧) + 1) * d⁄dX ℝ (Cs (k + 1 + 1))) =
          ((↑(k + 1) : ℝ⟦X⟧) + 1) * ((1 - X) * d⁄dX ℝ (Cs (k + 1 + 1))) := by ring
      have e2 : (1 - X) * (Ls * d⁄dX ℝ (Cs (k + 1)) + Cs (k + 1) * d⁄dX ℝ Ls) =
          Ls * ((1 - X) * d⁄dX ℝ (Cs (k + 1))) + Cs (k + 1) * ((1 - X) * d⁄dX ℝ Ls) := by ring
      rw [e1, e2, dC, dC, dL, ← ih]
      push_cast
      ring
    · simp [Cs, Ls]

lemma sum_bound_aux (m : ℕ) :
    (∑ i ∈ Finset.range (m + 7), ((i : ℝ)⁻¹ * (5 / 8 : ℝ) ^ i)) +
      (5 / 8 : ℝ) ^ (m + 7) / ((m + 7) * (3 / 8)) ≤ 1 := by
  induction m with
  | zero =>
    norm_num [Finset.sum_range_succ]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : ∀ a : ℝ, 0 < a → ((↑(m + 7) : ℝ))⁻¹ * a +
        a * (5 / 8) / ((↑(m + 1) + 7) * (3 / 8)) ≤ a / ((↑m + 7) * (3 / 8)) := by
      intro a ha
      push_cast
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [show ((m : ℝ) + 7)⁻¹ * a = a / (m + 7) by ring]
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg ha.le hm, mul_nonneg (mul_nonneg ha.le hm) hm]
    have h' := h ((5 / 8 : ℝ) ^ (m + 7)) (by positivity)
    rw [show m + 1 + 7 = (m + 7) + 1 by ring, pow_succ (5 / 8 : ℝ) (m + 7)]
    push_cast at h' ⊢
    linarith

lemma sum_bound (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((i : ℝ)⁻¹ * (5 / 8 : ℝ) ^ i) ≤ 1 := by
  have h1 : ∑ i ∈ Finset.range (n + 1), ((i : ℝ)⁻¹ * (5 / 8 : ℝ) ^ i) ≤
      ∑ i ∈ Finset.range (n + 7), ((i : ℝ)⁻¹ * (5 / 8 : ℝ) ^ i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro i _ _
      positivity
  have h2 := sum_bound_aux n
  have h3 : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ (n + 7) / ((n + 7) * (3 / 8)) := by positivity
  linarith

lemma bound (k : ℕ) : ∀ n : ℕ, (Nat.stirlingFirst n k : ℝ) / n.factorial ≤ (8 / 5 : ℝ) ^ n / k.factorial := by
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp
    | succ n => simp; positivity
  | succ k ih =>
    intro n
    have hc := congrArg (coeff n) (key k)
    have hl : coeff n (((k : ℝ⟦X⟧) + 1) * Cs (k + 1)) =
        ((k : ℝ) + 1) * ((Nat.stirlingFirst n (k + 1) : ℝ) / n.factorial) := by
      have : ((k : ℝ⟦X⟧) + 1) = PowerSeries.C ((k : ℝ) + 1) := by simp
      rw [this, coeff_C_mul]
      simp [Cs]
    rw [hl, coeff_mul] at hc
    have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 Ls * coeff p.2 (Cs k) ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 : ℝ)⁻¹ * ((8 / 5 : ℝ) ^ p.2 / k.factorial) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [Ls, Cs, coeff_mk]
      apply mul_le_mul_of_nonneg_left (ih p.2)
      positivity
    have he : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 : ℝ)⁻¹ * ((8 / 5 : ℝ) ^ p.2 / k.factorial) =
        (8 / 5 : ℝ) ^ n / k.factorial *
          ∑ i ∈ Finset.range (n + 1), ((i : ℝ)⁻¹ * (5 / 8 : ℝ) ^ i) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have : (8 / 5 : ℝ) ^ (n - i) = (8 / 5 : ℝ) ^ n * (5 / 8 : ℝ) ^ i := by
        rw [pow_sub₀ _ (by norm_num) (by omega)]
        rw [show (5 / 8 : ℝ) = (8 / 5)⁻¹ by norm_num, inv_pow]
      rw [this]
      ring
    have hb := sum_bound n
    have hpos : (0 : ℝ) ≤ (8 / 5 : ℝ) ^ n / k.factorial := by positivity
    have hfin : ((k : ℝ) + 1) * ((Nat.stirlingFirst n (k + 1) : ℝ) / n.factorial) ≤
        (8 / 5 : ℝ) ^ n / k.factorial := by
      rw [hc]
      calc _ ≤ _ := hs
        _ = _ := he
        _ ≤ (8 / 5 : ℝ) ^ n / k.factorial * 1 := mul_le_mul_of_nonneg_left hb hpos
        _ = _ := mul_one _
    rw [Nat.factorial_succ]
    push_cast
    have hk : (0 : ℝ) < k.factorial := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hk] at hfin
    ring_nf at hfin ⊢
    linarith

end OMA.P_mo_378900

theorem OMA.solution : type_of% @OMA.S_mo_378900.main := by
  intro n k
  rw [OMA.P_mo_378900.abs_s]
  have h := OMA.P_mo_378900.bound k n
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_div_iff₀ hn hk] at h
  rw [le_div_iff₀ hk]
  linarith
