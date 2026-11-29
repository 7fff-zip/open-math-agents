import OMAStatements.S_oeis_a265386
import Mathlib

open OMA.S_oeis_a265386

namespace A265386D

def S : List (ℕ × ℕ) := [(489, 276), (489, 277), (491, 276), (491, 284), (496, 276), (496, 277), (497, 272), (497, 273), (497, 276), (497, 284), (497, 308), (497, 309), (498, 274), (498, 275), (499, 273), (499, 275), (499, 309), (499, 311), (500, 272), (500, 304), (500, 308), (500, 316), (501, 277), (501, 279), (502, 273), (502, 274), (502, 275), (502, 278), (502, 279), (503, 274), (503, 275), (503, 278), (504, 312), (504, 313), (504, 318), (504, 319), (505, 313), (505, 315), (505, 317), (505, 319), (506, 308), (506, 309), (506, 310), (506, 311), (506, 314), (506, 316), (506, 317), (506, 318), (506, 319), (507, 308), (507, 309), (507, 314), (507, 316), (507, 317), (507, 318), (508, 313), (508, 315), (508, 317), (508, 319), (509, 313), (509, 315), (509, 316), (509, 317), (510, 296), (510, 297), (510, 312), (510, 313), (510, 314), (510, 315), (510, 318), (510, 319), (511, 296), (511, 297), (511, 313), (511, 314), (511, 315), (511, 318)]

lemma chk : ∀ p ∈ S, 256 ≤ p.1 ∧ p.1 < 512 ∧ 256 ≤ p.2 ∧ p.2 < 512 ∧
    ∀ c1 < 2, ∀ c2 < 2,
      (gray (gray p.2 + gray p.1 + c1) / 2,
        gray (gray (gray (gray p.2 + gray p.1 + c1)) + gray p.2 + c2) / 2) ∈ S := by
  decide +kernel

lemma gray_div (x j : ℕ) : gray x / 2 ^ j = gray (x / 2 ^ j) := by
  unfold gray
  change (x ^^^ x / 2) / 2 ^ j = (x / 2 ^ j) ^^^ (x / 2 ^ j / 2)
  rw [Nat.xor_div_two_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

lemma add_div_c (u v P : ℕ) (hP : 0 < P) : ∃ c < 2, (u + v) / P = u / P + v / P + c := by
  rw [Nat.add_div hP]
  split_ifs
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨0, by omega, rfl⟩

lemma rec3 (m : ℕ) : a (m + 3) = gray (gray (a (m + 2)) + gray (a (m + 1))) := rfl

lemma inv (j : ℕ) : (a (2 * j + 17) / 2 ^ j, a (2 * j + 18) / 2 ^ j) ∈ S := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hP : 0 < 2 ^ j := by positivity
    have e1 : a (2 * (j + 1) + 17) = gray (gray (a (2 * j + 18)) + gray (a (2 * j + 17))) := by
      rw [show 2 * (j + 1) + 17 = (2 * j + 16) + 3 by ring, rec3]
    have e2 : a (2 * (j + 1) + 18) = gray (gray (a (2 * (j + 1) + 17)) + gray (a (2 * j + 18))) := by
      rw [show 2 * (j + 1) + 18 = (2 * j + 17) + 3 by ring, rec3,
        show 2 * j + 17 + 2 = 2 * (j + 1) + 17 by ring]
    rw [e2, e1]
    generalize a (2 * j + 17) = x at ih
    generalize a (2 * j + 18) = y at ih
    obtain ⟨h1, h2, h3, h4, hc⟩ := chk _ ih
    obtain ⟨c1, hc1, hs1⟩ := add_div_c (gray y) (gray x) (2 ^ j) hP
    have hz : gray (gray y + gray x) / 2 ^ j = gray (gray (y / 2 ^ j) + gray (x / 2 ^ j) + c1) := by
      rw [gray_div, hs1, gray_div, gray_div]
    generalize hzd : gray (gray y + gray x) = z at hz
    obtain ⟨c2, hc2, hs2⟩ := add_div_c (gray z) (gray y) (2 ^ j) hP
    have hw : gray (gray z + gray y) / 2 ^ j =
        gray (gray (gray (gray (y / 2 ^ j) + gray (x / 2 ^ j) + c1)) + gray (y / 2 ^ j) + c2) := by
      rw [gray_div, hs2, gray_div, gray_div, hz]
    have q : ∀ t : ℕ, t / 2 ^ (j + 1) = t / 2 ^ j / 2 := by
      intro t; rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [q, q, hz, hw]
    exact hc c1 hc1 c2 hc2

lemma bnd (j : ℕ) : 2 ^ (j + 8) ≤ a (2 * j + 17) ∧ a (2 * j + 17) < 2 ^ (j + 9) ∧
    2 ^ (j + 8) ≤ a (2 * j + 18) ∧ a (2 * j + 18) < 2 ^ (j + 9) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := chk _ (inv j)
  have hP : 0 < 2 ^ j := by positivity
  rw [Nat.le_div_iff_mul_le hP] at h1 h3
  rw [Nat.div_lt_iff_lt_mul hP] at h2 h4
  have e8 : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
  have e9 : 2 ^ (j + 9) = 512 * 2 ^ j := by ring
  rw [e8, e9]
  omega

lemma limR (f : ℕ → ℝ) (r c1 c2 : ℝ) (hr : 0 < r) (hc1 : 0 < c1) (hc12 : c1 ≤ c2) (N : ℕ)
    (h : ∀ n ≥ N, c1 * r ^ n ≤ f n ∧ f n ≤ c2 * r ^ n) :
    Filter.Tendsto (fun n : ℕ => (f (2 * n) / f n) ^ ((1 : ℝ) / n)) Filter.atTop (nhds r) := by
  have hc2 : 0 < c2 := lt_of_lt_of_le hc1 hc12
  have key : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun n : ℕ => r * c ^ ((1 : ℝ) / n)) Filter.atTop (nhds r) := by
    intro c hc
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_const_rpow (a := c) (b := 0) hc.ne').tendsto.comp h1
    rw [Real.rpow_zero] at h2
    have h3 := h2.const_mul r
    rw [mul_one] at h3
    exact h3
  have hpow : ∀ n : ℕ, 1 ≤ n → (r ^ n) ^ ((1 : ℝ) / n) = r := by
    intro n hn
    rw [one_div, Real.pow_rpow_inv_natCast hr.le (by omega)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (key (c1 / c2) (by positivity))
    (key (c2 / c1) (by positivity)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨l1, u1⟩ := h n hnN
    obtain ⟨l2, u2⟩ := h (2 * n) (by omega)
    have hfn : 0 < f n := lt_of_lt_of_le (by positivity) l1
    have hratio : (c1 / c2) * r ^ n ≤ f (2 * n) / f n := by
      rw [le_div_iff₀ hfn]
      calc (c1 / c2) * r ^ n * f n ≤ (c1 / c2) * r ^ n * (c2 * r ^ n) := by gcongr
        _ = c1 * r ^ (2 * n) := by field_simp; ring
        _ ≤ f (2 * n) := l2
    calc r * (c1 / c2) ^ ((1 : ℝ) / n) = ((c1 / c2) * r ^ n) ^ ((1 : ℝ) / n) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow n hn1, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hratio (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨l1, u1⟩ := h n hnN
    obtain ⟨l2, u2⟩ := h (2 * n) (by omega)
    have hfn : 0 < f n := lt_of_lt_of_le (by positivity) l1
    have hf2 : 0 ≤ f (2 * n) := le_trans (by positivity) l2
    have hratio : f (2 * n) / f n ≤ (c2 / c1) * r ^ n := by
      rw [div_le_iff₀ hfn]
      calc f (2 * n) ≤ c2 * r ^ (2 * n) := u2
        _ = (c2 / c1) * r ^ n * (c1 * r ^ n) := by field_simp; ring
        _ ≤ (c2 / c1) * r ^ n * f n := by gcongr
    calc (f (2 * n) / f n) ^ ((1 : ℝ) / n) ≤ ((c2 / c1) * r ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (div_nonneg hf2 hfn.le) hratio (by positivity)
      _ = r * (c2 / c1) ^ ((1 : ℝ) / n) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow n hn1, mul_comm]

end A265386D

theorem OMA.solution : type_of% @OMA.S_oeis_a265386.main := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq : ∀ m : ℕ, Real.sqrt 2 ^ (2 * m) = 2 ^ m := by
    intro m
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  refine A265386D.limR (fun n => (a n : ℝ)) (Real.sqrt 2) (1 / 2) 2 hs (by norm_num)
    (by norm_num) 17 ?_
  intro n hn
  obtain ⟨j, hj⟩ : ∃ j, n = 2 * j + 17 ∨ n = 2 * j + 18 := ⟨(n - 17) / 2, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := A265386D.bnd j
  have hq : (0 : ℝ) < 2 ^ (j + 8) := by positivity
  rcases hj with rfl | rfl
  · have h1' : ((2 ^ (j + 8) : ℕ) : ℝ) ≤ a (2 * j + 17) := by exact_mod_cast h1
    have h2' : (a (2 * j + 17) : ℝ) ≤ ((2 ^ (j + 9) : ℕ) : ℝ) := by exact_mod_cast h2.le
    push_cast at h1' h2'
    have e : Real.sqrt 2 ^ (2 * j + 17) = 2 ^ (j + 8) * Real.sqrt 2 := by
      rw [show 2 * j + 17 = 2 * (j + 8) + 1 by ring, pow_succ, hsq]
    have e9 : (2 : ℝ) ^ (j + 9) = 2 * 2 ^ (j + 8) := by ring
    rw [e]
    constructor <;> nlinarith
  · have h1' : ((2 ^ (j + 8) : ℕ) : ℝ) ≤ a (2 * j + 18) := by exact_mod_cast h3
    have h2' : (a (2 * j + 18) : ℝ) ≤ ((2 ^ (j + 9) : ℕ) : ℝ) := by exact_mod_cast h4.le
    push_cast at h1' h2'
    have e : Real.sqrt 2 ^ (2 * j + 18) = 2 * 2 ^ (j + 8) := by
      rw [show 2 * j + 18 = 2 * (j + 9) by ring, hsq]
      ring
    have e9 : (2 : ℝ) ^ (j + 9) = 2 * 2 ^ (j + 8) := by ring
    rw [e]
    constructor <;> nlinarith
