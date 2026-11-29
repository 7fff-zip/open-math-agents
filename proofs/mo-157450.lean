import OMAStatements.S_mo_157450

namespace OMA.P_mo_157450

open Finset

/-- A shifted version `(k+2)^(-2d)` of the family `k^(-2d)` suggested in the comments. -/
noncomputable def f (k d : ℕ) : ℝ := ((1 : ℝ) / ((k : ℝ) + 2) ^ 2) ^ d

lemma f_pos (k d : ℕ) : 0 < f k d := by
  unfold f; positivity

lemma ratio_le (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma f_anti (k d : ℕ) : f k (d + 1) ≤ f k d := by
  unfold f
  rw [pow_succ]
  have h0 : 0 ≤ ((1 : ℝ) / ((k : ℝ) + 2) ^ 2) ^ d := by positivity
  nlinarith [ratio_le k]

lemma f_tendsto (k : ℕ) : Filter.Tendsto (f k) Filter.atTop (nhds 0) := by
  unfold f
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
  rw [div_lt_one (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma term_le (k d : ℕ) (hk : 1 ≤ k) :
    (k.choose d : ℝ) * f k d ≤ ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := by
  unfold f
  have hc : (k.choose d : ℝ) ≤ (k : ℝ) ^ d := by
    exact_mod_cast Nat.choose_le_pow k d
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ((1 : ℝ) / ((k : ℝ) + 2) ^ 2) ^ d
      = ((1 : ℝ) / ((k : ℝ) + 2)) ^ d * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  have hpos : 0 ≤ ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := by positivity
  have hb : (k : ℝ) ^ d * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc (k.choose d : ℝ) * (((1 : ℝ) / ((k : ℝ) + 2)) ^ d * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d)
      ≤ (k : ℝ) ^ d * (((1 : ℝ) / ((k : ℝ) + 2)) ^ d * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d) := by
        apply mul_le_mul_of_nonneg_right hc; positivity
    _ = ((k : ℝ) ^ d * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d) * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := by ring
    _ ≤ 1 * ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := by
        apply mul_le_mul_of_nonneg_right hb hpos
    _ = ((1 : ℝ) / ((k : ℝ) + 2)) ^ d := one_mul _

/-- Geometric tail: `∑_{d=2}^{k} q^d ≤ q^2/(1-q)` with `q = 1/(k+2)`, which is `≤ 1/k`. -/
lemma geom_le (k : ℕ) (hk : 2 ≤ k) :
    ∑ d ∈ Icc 2 k, ((1 : ℝ) / ((k : ℝ) + 2)) ^ d ≤ 1 / k := by
  set q : ℝ := (1 : ℝ) / ((k : ℝ) + 2) with hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have q0 : 0 ≤ q := by positivity
  have q1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hsub : Icc 2 k ⊆ range (k + 1) := by
    intro d hd; simp only [mem_Icc] at hd; simp only [mem_range]; omega
  -- crude bound: each term is at most q^2, and there are at most k terms
  have hterm : ∀ d ∈ Icc 2 k, q ^ d ≤ q ^ 2 := by
    intro d hd
    simp only [mem_Icc] at hd
    exact pow_le_pow_of_le_one q0 q1.le hd.1
  have hcard : ((Icc 2 k).card : ℝ) ≤ k := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : k + 1 - 2 ≤ k)
  calc ∑ d ∈ Icc 2 k, q ^ d ≤ ∑ _d ∈ Icc 2 k, q ^ 2 := sum_le_sum hterm
    _ = ((Icc 2 k).card : ℝ) * q ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * q ^ 2 := by apply mul_le_mul_of_nonneg_right hcard; positivity
    _ ≤ 1 / k := by
        rw [hq, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

theorem solution_main : ∃ f : ℕ → ℕ → ℝ,
    (∀ k d, 0 < f k d) ∧
    (∀ k d, f k (d + 1) ≤ f k d) ∧
    (∀ k, Filter.Tendsto (f k) Filter.atTop (nhds 0)) ∧
    ∀ k, 2 ≤ k → ∑ d ∈ Finset.Icc 2 k, (k.choose d : ℝ) * f k d ≤ 1 / k := by
  refine ⟨f, f_pos, f_anti, f_tendsto, ?_⟩
  intro k hk
  calc ∑ d ∈ Icc 2 k, (k.choose d : ℝ) * f k d
      ≤ ∑ d ∈ Icc 2 k, ((1 : ℝ) / ((k : ℝ) + 2)) ^ d :=
        sum_le_sum (fun d _ => term_le k d (by omega))
    _ ≤ 1 / k := geom_le k hk

end OMA.P_mo_157450

theorem OMA.solution : type_of% @OMA.S_mo_157450.main := OMA.P_mo_157450.solution_main
