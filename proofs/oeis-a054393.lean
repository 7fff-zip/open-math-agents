import OMAStatements.S_oeis_a054393
import Mathlib

namespace A054393P

open Finset PowerSeries OMA.S_oeis_a054393

def f : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | k + 1, i => f k (i + 1) + (if i < 5 then f k i else 0) + ∑ j ∈ range i, f k j

theorem mat_sum (N : ℕ) (i : Fin N) (g : ℕ → ℕ) :
    ∑ j : Fin N, M N i j * g j.val =
      (if i.val + 1 < N then g (i.val + 1) else 0) + (if i.val < 5 then g i.val else 0) +
        ∑ j ∈ range i.val, g j := by
  have h1 : ∀ j : Fin N, M N i j * g j.val =
      (fun j : ℕ => (if j < i.val then g j else 0) + (if j = i.val ∧ i.val < 5 then g j else 0) +
        (if j = i.val + 1 then g j else 0)) j.val := by
    intro j
    simp only [M, Fin.ext_iff]
    split_ifs <;> (try simp) <;> omega
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j < i.val then g j else 0) +
    (if j = i.val ∧ i.val < 5 then g j else 0) + (if j = i.val + 1 then g j else 0)) N]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ j ∈ range N, (if j < i.val then g j else 0) = ∑ j ∈ range i.val, g j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp only [mem_filter, mem_range]; omega
  have hB : ∑ j ∈ range N, (if j = i.val ∧ i.val < 5 then g j else 0) =
      (if i.val < 5 then g i.val else 0) := by
    by_cases h5 : i.val < 5
    · simp [h5, i.isLt]
    · simp [h5]
  have hC : ∑ j ∈ range N, (if j = i.val + 1 then g j else 0) =
      (if i.val + 1 < N then g (i.val + 1) else 0) := by
    simp
  rw [hA, hB, hC]; ring

theorem trunc (m : ℕ) : ∀ k : ℕ, ∀ i : Fin (m + 1), i.val + k ≤ m + 1 →
    (M (m + 1) ^ k) i 0 = f k i.val := by
  intro k
  induction k with
  | zero =>
    intro i _
    rw [pow_zero, Matrix.one_apply]
    simp only [f]
    by_cases h : i.val = 0
    · have h' : i = 0 := Fin.ext h
      rw [if_pos h', if_pos h]
    · have h' : i ≠ 0 := fun e => h (by rw [e]; rfl)
      rw [if_neg h', if_neg h]
  | succ k ih =>
    intro i hi
    rw [pow_succ', Matrix.mul_apply]
    have hc : ∀ j : Fin (m + 1), M (m + 1) i j * (M (m + 1) ^ k) j 0 = M (m + 1) i j * f k j.val := by
      intro j
      by_cases hj : j.val ≤ i.val + 1
      · rw [ih j (by omega)]
      · have : M (m + 1) i j = 0 := by
          simp only [M]; rw [if_neg]; rw [Fin.ext_iff]; omega
        rw [this, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hc j), mat_sum]
    simp only [f]
    by_cases hlt : i.val + 1 < m + 1
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hk : k = 0 := by omega
      subst hk
      simp [f]

theorem a_eq_f (n : ℕ) : a n = f n 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    show (M (n + 1) ^ (n + 1)) 0 0 = f (n + 1) 0
    exact trunc n (n + 1) 0 (by simp)

def sc : ℕ → ℚ
  | 0 => 0
  | n + 1 => (if n = 0 then 1 else 0) + sc n + ∑ i : Fin (n + 1), sc i.val * sc (n - i.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

noncomputable def sg : PowerSeries ℚ := PowerSeries.mk sc

theorem hs : sg = X * (1 + sg + sg ^ 2) := by
  ext n
  cases n with
  | zero => simp [sg, sc]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, map_add, map_add, sq, PowerSeries.coeff_mul]
    simp only [sg, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [sc]
    rw [Fin.sum_univ_eq_sum_range (fun i => sc i * sc (n - i)) (n + 1),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem hsrel : X * sg ^ 2 + (X - 1) * sg + X = 0 := by
  linear_combination -hs

end A054393P

namespace A054393P

open Finset PowerSeries OMA.S_oeis_a054393

noncomputable def Fser (i : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k => (f k i : ℚ)

theorem hF (i : ℕ) : Fser i = (if i = 0 then 1 else 0) +
    X * (Fser (i + 1) + (if i < 5 then Fser i else 0) + ∑ j ∈ range i, Fser j) := by
  ext n
  cases n with
  | zero =>
    by_cases h : i = 0 <;> simp [Fser, f, h]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_add, map_add, map_sum]
    have h0 : PowerSeries.coeff (n + 1) (if i = 0 then (1 : PowerSeries ℚ) else 0) = 0 := by
      split_ifs <;> simp
    rw [h0, zero_add]
    simp only [Fser, PowerSeries.coeff_mk, f]
    push_cast
    split_ifs <;> simp

noncomputable def G1 : PowerSeries ℚ := 1 - 3 * X + X ^ 2 - X * sg + 2 * X ^ 2 * sg
noncomputable def G2 : PowerSeries ℚ := 1 - 2 * X - X * sg + X ^ 2 * sg
noncomputable def G3 : PowerSeries ℚ := 1 - X - X * sg
noncomputable def G4 : PowerSeries ℚ := 1 - X * sg
noncomputable def Hs : PowerSeries ℚ := G1 * (1 - X) - X * G2
noncomputable def Ws : PowerSeries ℚ := Hs * (1 - X) - X ^ 2 * G1

noncomputable def Phi : ℕ → PowerSeries ℚ
  | 0 => Hs
  | 1 => X * G1
  | 2 => X * G2
  | 3 => X * G3
  | 4 => X * G4
  | m + 5 => X * (1 + sg) ^ m

theorem hPhi_tail (m : ℕ) : Phi (m + 5) = X * (Phi (m + 6) + ∑ j ∈ range (m + 5), Phi j) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Phi, Hs, G1, G2, G3, G4]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : Phi (m + 1 + 5) = X * (1 + sg) ^ (m + 1) := rfl
    have e2 : Phi (m + 1 + 6) = X * (1 + sg) ^ (m + 2) := rfl
    have e3 : Phi (m + 5) = X * (1 + sg) ^ m := rfl
    have e4 : Phi (m + 6) = X * (1 + sg) ^ (m + 1) := rfl
    rw [e3, e4] at ih
    rw [e, e2, e3]
    linear_combination ih + (-X * (1 + sg) ^ m) * hsrel

theorem hPhi (i : ℕ) : Phi i = (if i = 0 then Ws else 0) +
    X * (Phi (i + 1) + (if i < 5 then Phi i else 0) + ∑ j ∈ range i, Phi j) := by
  match i with
  | 0 => simp [Phi, Ws]; ring
  | 1 => simp [Phi, Hs]; ring
  | 2 => simp [Finset.sum_range_succ, Phi, Hs, G1, G2, G3]; ring
  | 3 => simp [Finset.sum_range_succ, Phi, Hs, G1, G2, G3, G4]; ring
  | 4 => simp [Finset.sum_range_succ, Phi, Hs, G1, G2, G3, G4]; ring
  | m + 5 =>
    have h1 : ¬ (m + 5 = 0) := by omega
    have h2 : ¬ (m + 5 < 5) := by omega
    rw [if_neg h1, if_neg h2, zero_add, add_zero]
    exact hPhi_tail m

theorem uniq (Ψ : ℕ → PowerSeries ℚ)
    (h : ∀ i, Ψ i = X * (Ψ (i + 1) + (if i < 5 then Ψ i else 0) + ∑ j ∈ range i, Ψ j)) :
    ∀ n i, PowerSeries.coeff n (Ψ i) = 0 := by
  intro n
  induction n with
  | zero => intro i; rw [h i]; simp
  | succ n ih =>
    intro i
    rw [h i, PowerSeries.coeff_succ_X_mul, map_add, map_add, map_sum]
    rw [ih (i + 1)]
    have : PowerSeries.coeff n (if i < 5 then Ψ i else 0) = 0 := by
      split_ifs
      · exact ih i
      · simp
    rw [this]
    simp [ih]

theorem WF0 : Ws * Fser 0 = Hs := by
  let Ψ : ℕ → PowerSeries ℚ := fun i => Ws * Fser i - Phi i
  have hΨ : ∀ i, Ψ i = X * (Ψ (i + 1) + (if i < 5 then Ψ i else 0) + ∑ j ∈ range i, Ψ j) := by
    intro i
    have e1 := hF i
    have e2 := hPhi i
    simp only [Ψ, Finset.sum_sub_distrib, ← Finset.mul_sum]
    split_ifs at e1 e2 ⊢ <;> linear_combination Ws * e1 - e2
  have h0 : Ψ 0 = 0 := PowerSeries.ext fun n => by rw [uniq Ψ hΨ n 0, map_zero]
  have : Ws * Fser 0 - Hs = 0 := h0
  exact sub_eq_zero.mp this

end A054393P

namespace A054393P

open Finset PowerSeries OMA.S_oeis_a054393

noncomputable def Aser : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

theorem Aser_eq : Aser = Fser 0 := by
  ext n; simp [Aser, Fser, a_eq_f]

theorem hWA : Ws * Aser = Hs := by rw [Aser_eq]; exact WF0

theorem dmul (p q : PowerSeries ℚ) :
    derivative ℚ (p * q) = p * derivative ℚ q + q * derivative ℚ p := by
  simpa [smul_eq_mul] using Derivation.leibniz (derivative ℚ) p q

theorem d2 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from rfl]; exact derivative_C

theorem d3 : derivative ℚ (3 : PowerSeries ℚ) = 0 := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from rfl]; exact derivative_C

theorem d4 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from rfl]; exact derivative_C

theorem d5 : derivative ℚ (5 : PowerSeries ℚ) = 0 := by
  rw [show (5 : PowerSeries ℚ) = C (5 : ℚ) from rfl]; exact derivative_C

theorem d6 : derivative ℚ (6 : PowerSeries ℚ) = 0 := by
  rw [show (6 : PowerSeries ℚ) = C (6 : ℚ) from rfl]; exact derivative_C

theorem d10 : derivative ℚ (10 : PowerSeries ℚ) = 0 := by
  rw [show (10 : PowerSeries ℚ) = C (10 : ℚ) from rfl]; exact derivative_C

theorem dX2 : derivative ℚ (X ^ 2 : PowerSeries ℚ) = 2 * X := by
  rw [sq, dmul, derivative_X]; ring

theorem dX3 : derivative ℚ (X ^ 3 : PowerSeries ℚ) = 3 * X ^ 2 := by
  rw [pow_succ, dmul, dX2, derivative_X]; ring

theorem dX4 : derivative ℚ (X ^ 4 : PowerSeries ℚ) = 4 * X ^ 3 := by
  rw [pow_succ, dmul, dX3, derivative_X]; ring

theorem hd : X * (1 - X - 2 * X * sg) * derivative ℚ sg = sg := by
  have h := congrArg (derivative ℚ) hs
  rw [dmul, derivative_X, map_add, map_add, derivative_one, sq, dmul] at h
  linear_combination X * h - hs

theorem Hs_eq : Hs = (1 - 5 * X + 6 * X ^ 2 - X ^ 3) + (-X + 4 * X ^ 2 - 3 * X ^ 3) * sg := by
  simp only [Hs, G1, G2]; ring

theorem Ws_eq : Ws = (1 - 6 * X + 10 * X ^ 2 - 4 * X ^ 3) +
    (-X + 5 * X ^ 2 - 6 * X ^ 3 + X ^ 4) * sg := by
  simp only [Ws, Hs, G1, G2]; ring

theorem dHs : derivative ℚ Hs = (-5 + 12 * X - 3 * X ^ 2) + (-1 + 8 * X - 9 * X ^ 2) * sg +
    (-X + 4 * X ^ 2 - 3 * X ^ 3) * derivative ℚ sg := by
  rw [Hs_eq, map_add, dmul]
  simp only [map_add, map_sub, map_neg, dmul, derivative_X, derivative_one, d3, d4, d5, d6, d10, dX2, dX3]
  ring

theorem dWs : derivative ℚ Ws = (-6 + 20 * X - 12 * X ^ 2) +
    (-1 + 10 * X - 18 * X ^ 2 + 4 * X ^ 3) * sg +
    (-X + 5 * X ^ 2 - 6 * X ^ 3 + X ^ 4) * derivative ℚ sg := by
  rw [Ws_eq, map_add, dmul]
  simp only [map_add, map_sub, map_neg, dmul, derivative_X, derivative_one, d3, d4, d5, d6, d10, dX2, dX3, dX4]
  ring

theorem ne_of_c0 (p : PowerSeries ℚ) (h : PowerSeries.constantCoeff p = 1) : p ≠ 0 := by
  intro h0; rw [h0, map_zero] at h; exact zero_ne_one h

theorem Aser_ode :
    (-X + 10 * X ^ 2 - 35 * X ^ 3 + 44 * X ^ 4 + 10 * X ^ 5 - 55 * X ^ 6 + 22 * X ^ 7 - 3 * X ^ 8) *
      derivative ℚ Aser +
    (3 - 23 * X + 50 * X ^ 2 + 6 * X ^ 3 - 116 * X ^ 4 + 82 * X ^ 5 - 3 * X ^ 6 - 3 * X ^ 7) * Aser +
    (-3 + 21 * X - 39 * X ^ 2 - 15 * X ^ 3 + 85 * X ^ 4 - 43 * X ^ 5) = 0 := by
  have hdiff : derivative ℚ Ws * Aser + Ws * derivative ℚ Aser = derivative ℚ Hs := by
    rw [← hWA, dmul]; ring
  rw [dWs, dHs] at hdiff
  have hW2 := hWA
  rw [Ws_eq, Hs_eq] at hW2
  rw [Ws_eq] at hdiff
  set c1 : PowerSeries ℚ := -1 + 10 * X - 35 * X ^ 2 + 44 * X ^ 3 + 10 * X ^ 4 - 55 * X ^ 5 + 22 * X ^ 6 - 3 * X ^ 7 with hc1
  set D : PowerSeries ℚ := 1 - X - 2 * X * sg with hD
  set W : PowerSeries ℚ := (1 - 6 * X + 10 * X ^ 2 - 4 * X ^ 3) +
    (-X + 5 * X ^ 2 - 6 * X ^ 3 + X ^ 4) * sg with hW
  set Wd : PowerSeries ℚ := (-6 + 20 * X - 12 * X ^ 2) +
    (-1 + 10 * X - 18 * X ^ 2 + 4 * X ^ 3) * sg +
    (-X + 5 * X ^ 2 - 6 * X ^ 3 + X ^ 4) * derivative ℚ sg with hWd
  set c0 : PowerSeries ℚ := 3 - 23 * X + 50 * X ^ 2 + 6 * X ^ 3 - 116 * X ^ 4 + 82 * X ^ 5 - 3 * X ^ 6 - 3 * X ^ 7 with hc0
  have key : X * D * W ^ 2 * ((-X + 10 * X ^ 2 - 35 * X ^ 3 + 44 * X ^ 4 + 10 * X ^ 5 - 55 * X ^ 6 + 22 * X ^ 7 - 3 * X ^ 8) *
      derivative ℚ Aser + c0 * Aser +
      (-3 + 21 * X - 39 * X ^ 2 - 15 * X ^ 3 + 85 * X ^ 4 - 43 * X ^ 5)) = 0 := by
    linear_combination (c1 * X ^ 2 * D * W) * hdiff + (c0 * X * D * W - c1 * X ^ 2 * D * Wd) * hW2 +
      ((-1) * X ^ 8 * sg ^ 0 + (10) * X ^ 9 * sg ^ 0 + (-35) * X ^ 10 * sg ^ 0 + (44) * X ^ 11 * sg ^ 0 + (10) * X ^ 12 * sg ^ 0 + (-55) * X ^ 13 * sg ^ 0 + (22) * X ^ 14 * sg ^ 0 + (-3) * X ^ 15 * sg ^ 0) * hd + ((5) * X ^ 8 * sg ^ 0 + (-44) * X ^ 9 * sg ^ 0 + (-6) * X ^ 9 * sg ^ 1 + (147) * X ^ 10 * sg ^ 0 + (46) * X ^ 10 * sg ^ 1 + (-232) * X ^ 11 * sg ^ 0 + (-128) * X ^ 11 * sg ^ 1 + (172) * X ^ 12 * sg ^ 0 + (152) * X ^ 12 * sg ^ 1 + (-60) * X ^ 13 * sg ^ 0 + (-64) * X ^ 13 * sg ^ 1 + (12) * X ^ 14 * sg ^ 0 + (20) * X ^ 14 * sg ^ 1) * hsrel
  have hX : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  have hDne : D ≠ 0 := ne_of_c0 _ (by simp [hD])
  have hWne : W ≠ 0 := ne_of_c0 _ (by simp [hW])
  have hprod : X * D * W ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hX hDne) (pow_ne_zero _ hWne)
  exact (mul_eq_zero.mp key).resolve_left hprod

end A054393P

namespace A054393P

open Finset PowerSeries OMA.S_oeis_a054393

theorem coeff_dA (k n : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff n (X ^ k * derivative ℚ Aser) =
      ((n - k : ℕ) + 1 : ℚ) * (a (n - k + 1) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hk, PowerSeries.coeff_derivative]
  simp only [Aser, PowerSeries.coeff_mk]
  ring

theorem coeff_dA8 (n : ℕ) (hn : 7 ≤ n) :
    PowerSeries.coeff n (X ^ 8 * derivative ℚ Aser) = ((n : ℚ) - 7) * (a (n - 7) : ℚ) := by
  by_cases h8 : 8 ≤ n
  · rw [coeff_dA 8 n h8]
    have e : n - 8 + 1 = n - 7 := by omega
    rw [e, Nat.cast_sub h8]; push_cast; ring
  · have e : n = 7 := by omega
    subst e
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    simp

theorem coeff_A (k n : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff n (X ^ k * Aser) = (a (n - k) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hk]
  simp [Aser]

theorem ode_split :
    (-X + 10 * X ^ 2 - 35 * X ^ 3 + 44 * X ^ 4 + 10 * X ^ 5 - 55 * X ^ 6 + 22 * X ^ 7 - 3 * X ^ 8) * derivative ℚ Aser + (3 - 23 * X + 50 * X ^ 2 + 6 * X ^ 3 - 116 * X ^ 4 + 82 * X ^ 5 - 3 * X ^ 6 - 3 * X ^ 7) * Aser + (-3 + 21 * X - 39 * X ^ 2 - 15 * X ^ 3 + 85 * X ^ 4 - 43 * X ^ 5) =
    (PowerSeries.C (-1 : ℚ) * (X ^ 1 * derivative ℚ Aser) +
      PowerSeries.C (10 : ℚ) * (X ^ 2 * derivative ℚ Aser) +
      PowerSeries.C (-35 : ℚ) * (X ^ 3 * derivative ℚ Aser) +
      PowerSeries.C (44 : ℚ) * (X ^ 4 * derivative ℚ Aser) +
      PowerSeries.C (10 : ℚ) * (X ^ 5 * derivative ℚ Aser) +
      PowerSeries.C (-55 : ℚ) * (X ^ 6 * derivative ℚ Aser) +
      PowerSeries.C (22 : ℚ) * (X ^ 7 * derivative ℚ Aser) +
      PowerSeries.C (-3 : ℚ) * (X ^ 8 * derivative ℚ Aser)) +
    (PowerSeries.C (3 : ℚ) * (X ^ 0 * Aser) +
      PowerSeries.C (-23 : ℚ) * (X ^ 1 * Aser) +
      PowerSeries.C (50 : ℚ) * (X ^ 2 * Aser) +
      PowerSeries.C (6 : ℚ) * (X ^ 3 * Aser) +
      PowerSeries.C (-116 : ℚ) * (X ^ 4 * Aser) +
      PowerSeries.C (82 : ℚ) * (X ^ 5 * Aser) +
      PowerSeries.C (-3 : ℚ) * (X ^ 6 * Aser) +
      PowerSeries.C (-3 : ℚ) * (X ^ 7 * Aser)) +
    (PowerSeries.C (-3 : ℚ) * (X ^ 0 * 1) +
      PowerSeries.C (21 : ℚ) * (X ^ 1 * 1) +
      PowerSeries.C (-39 : ℚ) * (X ^ 2 * 1) +
      PowerSeries.C (-15 : ℚ) * (X ^ 3 * 1) +
      PowerSeries.C (85 : ℚ) * (X ^ 4 * 1) +
      PowerSeries.C (-43 : ℚ) * (X ^ 5 * 1)) := by
  have c3 : (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) := rfl
  have c6 : (6 : PowerSeries ℚ) = PowerSeries.C (6 : ℚ) := rfl
  have c10 : (10 : PowerSeries ℚ) = PowerSeries.C (10 : ℚ) := rfl
  have c15 : (15 : PowerSeries ℚ) = PowerSeries.C (15 : ℚ) := rfl
  have c21 : (21 : PowerSeries ℚ) = PowerSeries.C (21 : ℚ) := rfl
  have c22 : (22 : PowerSeries ℚ) = PowerSeries.C (22 : ℚ) := rfl
  have c23 : (23 : PowerSeries ℚ) = PowerSeries.C (23 : ℚ) := rfl
  have c35 : (35 : PowerSeries ℚ) = PowerSeries.C (35 : ℚ) := rfl
  have c39 : (39 : PowerSeries ℚ) = PowerSeries.C (39 : ℚ) := rfl
  have c43 : (43 : PowerSeries ℚ) = PowerSeries.C (43 : ℚ) := rfl
  have c44 : (44 : PowerSeries ℚ) = PowerSeries.C (44 : ℚ) := rfl
  have c50 : (50 : PowerSeries ℚ) = PowerSeries.C (50 : ℚ) := rfl
  have c55 : (55 : PowerSeries ℚ) = PowerSeries.C (55 : ℚ) := rfl
  have c82 : (82 : PowerSeries ℚ) = PowerSeries.C (82 : ℚ) := rfl
  have c85 : (85 : PowerSeries ℚ) = PowerSeries.C (85 : ℚ) := rfl
  have c116 : (116 : PowerSeries ℚ) = PowerSeries.C (116 : ℚ) := rfl
  simp only [map_neg, map_one, ← c3, ← c6, ← c10, ← c15, ← c21, ← c22, ← c23, ← c35, ← c39, ← c43, ← c44, ← c50, ← c55, ← c82, ← c85, ← c116]
  ring

theorem final (n : ℕ) (hn : 7 ≤ n) :
    (-(n : ℚ) + 3) * a n
        + (10 * (n : ℚ) - 33) * a (n - 1)
        + 5 * (-7 * (n : ℚ) + 24) * a (n - 2)
        + 2 * (22 * (n : ℚ) - 63) * a (n - 3)
        + 2 * (5 * (n : ℚ) - 78) * a (n - 4)
        + (-55 * (n : ℚ) + 357) * a (n - 5)
        + (22 * (n : ℚ) - 135) * a (n - 6)
        + 3 * (-(n : ℚ) + 6) * a (n - 7) = 0 := by
  have hode := congrArg (PowerSeries.coeff n) Aser_ode
  rw [ode_split, map_zero] at hode
  simp only [map_add, PowerSeries.coeff_C_mul, mul_one] at hode
  rw [coeff_dA 1 n (by omega), coeff_dA 2 n (by omega), coeff_dA 3 n (by omega), coeff_dA 4 n (by omega), coeff_dA 5 n (by omega), coeff_dA 6 n (by omega), coeff_dA 7 n (by omega), coeff_dA8 n hn,
    coeff_A 0 n (by omega), coeff_A 1 n (by omega), coeff_A 2 n (by omega), coeff_A 3 n (by omega), coeff_A 4 n (by omega), coeff_A 5 n (by omega), coeff_A 6 n (by omega), coeff_A 7 n (by omega)] at hode
  simp only [PowerSeries.coeff_X_pow] at hode
  have e0 : n ≠ 0 := by omega
  have e1 : n ≠ 1 := by omega
  have e2 : n ≠ 2 := by omega
  have e3 : n ≠ 3 := by omega
  have e4 : n ≠ 4 := by omega
  have e5 : n ≠ 5 := by omega
  simp only [e0, e1, e2, e3, e4, e5, if_false, mul_zero, add_zero] at hode
  have s1 : n - 1 + 1 = n := by omega
  have s2 : n - 2 + 1 = n - 1 := by omega
  have s3 : n - 3 + 1 = n - 2 := by omega
  have s4 : n - 4 + 1 = n - 3 := by omega
  have s5 : n - 5 + 1 = n - 4 := by omega
  have s6 : n - 6 + 1 = n - 5 := by omega
  have s7 : n - 7 + 1 = n - 6 := by omega
  rw [s1, s2, s3, s4, s5, s6, s7, Nat.sub_zero] at hode
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
  have c7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c1, c2, c3, c4, c5, c6, c7] at hode
  linear_combination hode

end A054393P

theorem OMA.solution : type_of% @OMA.S_oeis_a054393.main := by
  intro n hn
  have h := A054393P.final n hn
  exact_mod_cast h
