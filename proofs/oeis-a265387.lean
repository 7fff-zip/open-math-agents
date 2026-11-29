import OMAStatements.S_oeis_a265387
import Mathlib

open OMA.S_oeis_a265387

namespace A265387D

lemma gray_hi (L x : ℕ) (h1 : 2 * 2 ^ L ≤ x) (h2 : x < 3 * 2 ^ L) :
    3 * 2 ^ L ≤ Nat.xor x (x / 2) ∧ Nat.xor x (x / 2) < 4 * 2 ^ L := by
  have hp : 0 < 2 ^ L := by positivity
  have hq1 : x / 2 ^ L = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hq2 : x / 2 / 2 ^ L = 1 := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hz : Nat.xor x (x / 2) / 2 ^ L = 3 := by
    change (x ^^^ x / 2) / 2 ^ L = 3
    rw [Nat.xor_div_two_pow, hq1, hq2]
    decide
  have hr : Nat.xor x (x / 2) % 2 ^ L < 2 ^ L := Nat.mod_lt _ hp
  have hd := Nat.div_add_mod (Nat.xor x (x / 2)) (2 ^ L)
  rw [hz] at hd
  generalize Nat.xor x (x / 2) % 2 ^ L = r at hr hd
  generalize Nat.xor x (x / 2) = z at hd ⊢
  generalize 2 ^ L = P at hr hd ⊢
  constructor <;> omega

lemma lim2 (f : ℕ → ℝ) (c1 c2 : ℝ) (hc1 : 0 < c1) (hc12 : c1 ≤ c2) (N : ℕ)
    (h : ∀ n ≥ N, c1 * 2 ^ n ≤ f n ∧ f n ≤ c2 * 2 ^ n) :
    Filter.Tendsto (fun n : ℕ => (f (2 * n) / f n) ^ ((1 : ℝ) / n)) Filter.atTop (nhds 2) := by
  have hc2 : 0 < c2 := lt_of_lt_of_le hc1 hc12
  have key : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun n : ℕ => 2 * c ^ ((1 : ℝ) / n)) Filter.atTop (nhds 2) := by
    intro c hc
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_const_rpow (a := c) (b := 0) hc.ne').tendsto.comp h1
    rw [Real.rpow_zero] at h2
    have h3 := h2.const_mul 2
    rw [mul_one] at h3
    exact h3
  have hpow : ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n) ^ ((1 : ℝ) / n) = 2 := by
    intro n hn
    rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (key (c1 / c2) (by positivity))
    (key (c2 / c1) (by positivity)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨l1, u1⟩ := h n hnN
    obtain ⟨l2, u2⟩ := h (2 * n) (by omega)
    have hfn : 0 < f n := lt_of_lt_of_le (by positivity) l1
    have hratio : (c1 / c2) * 2 ^ n ≤ f (2 * n) / f n := by
      rw [le_div_iff₀ hfn]
      calc (c1 / c2) * 2 ^ n * f n ≤ (c1 / c2) * 2 ^ n * (c2 * 2 ^ n) := by gcongr
        _ = c1 * 2 ^ (2 * n) := by field_simp; ring
        _ ≤ f (2 * n) := l2
    calc 2 * (c1 / c2) ^ ((1 : ℝ) / n) = ((c1 / c2) * 2 ^ n) ^ ((1 : ℝ) / n) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow n hn1, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hratio (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨l1, u1⟩ := h n hnN
    obtain ⟨l2, u2⟩ := h (2 * n) (by omega)
    have hfn : 0 < f n := lt_of_lt_of_le (by positivity) l1
    have hf2 : 0 ≤ f (2 * n) := le_trans (by positivity) l2
    have hratio : f (2 * n) / f n ≤ (c2 / c1) * 2 ^ n := by
      rw [div_le_iff₀ hfn]
      calc f (2 * n) ≤ c2 * 2 ^ (2 * n) := u2
        _ = (c2 / c1) * 2 ^ n * (c1 * 2 ^ n) := by field_simp; ring
        _ ≤ (c2 / c1) * 2 ^ n * f n := by gcongr
    calc (f (2 * n) / f n) ^ ((1 : ℝ) / n) ≤ ((c2 / c1) * 2 ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (div_nonneg hf2 hfn.le) hratio (by positivity)
      _ = 2 * (c2 / c1) ^ ((1 : ℝ) / n) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow n hn1, mul_comm]


lemma inv (n : ℕ) : 2 * 2 ^ n ≤ a (n + 3) ∧ a (n + 3) < 3 * 2 ^ n ∧
    2 * 2 ^ (n + 1) ≤ a (n + 4) ∧ a (n + 4) < 3 * 2 ^ (n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : a (n + 1 + 4) = gray (a (n + 4)) + gray (a (n + 3)) := rfl
    have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    obtain ⟨g1, g2⟩ := gray_hi (n + 1) (a (n + 4)) (by omega) (by omega)
    obtain ⟨g3, g4⟩ := gray_hi n (a (n + 3)) (by omega) (by omega)
    refine ⟨h3, h4, ?_, ?_⟩
    · rw [e]; unfold gray; omega
    · rw [e]; unfold gray; omega

end A265387D

theorem OMA.solution : type_of% @OMA.S_oeis_a265387.main := by
  refine A265387D.lim2 (fun n => (a n : ℝ)) (1 / 4) (3 / 8) (by norm_num) (by norm_num) 3 ?_
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨h1, h2, -, -⟩ := A265387D.inv m
  have e : (2 : ℝ) ^ (m + 3) = 8 * 2 ^ m := by ring
  have h1' : ((2 * 2 ^ m : ℕ) : ℝ) ≤ a (m + 3) := by exact_mod_cast h1
  have h2' : (a (m + 3) : ℝ) ≤ ((3 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2.le
  push_cast at h1' h2'
  constructor <;> simp only [e] <;> linarith
