import OMAStatements.S_mo_259127
import Mathlib

open OMA.S_mo_259127 Filter
open scoped Topology

private lemma binom (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*x^k) = (1+x)^n := by
  rw [add_comm 1 x, add_pow]
  simp [mul_comm]

private lemma envelope (f : ℕ → ℝ) (a b L e C : ℝ)
    (h : ∀ k : ℕ, |f k-L*a^k| ≤ e*a^k+C*b^k) (n : ℕ) :
    |transform f n-L*(1+a)^n| ≤ e*(1+a)^n+C*(1+b)^n := by
  calc
    _ = |∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*(f k-L*a^k)| := by
      congr 1
      simp only [transform, ← binom, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k ∈ Finset.range (n+1), |(n.choose k : ℝ)*(f k-L*a^k)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*(e*a^k+C*b^k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [← binom, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_259127.main := by
  intro f a L ha hf
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hf (ε/2) (by positivity)
  let b := a/2
  have hb : 0 < b := by dsimp [b]; positivity
  let C := ∑ j ∈ Finset.range N, |f j-L*a^j|/b^j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg hb.le _)
  have bound (k : ℕ) : |f k-L*a^k| ≤ (ε/2)*a^k+C*b^k := by
    by_cases hk : k < N
    · have hsm : |f k-L*a^k| / b^k ≤ C := Finset.single_le_sum
          (f := fun j => |f j-L*a^j|/b^j)
          (fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg hb.le _)) (Finset.mem_range.mpr hk)
      exact ((div_le_iff₀ (pow_pos hb _)).mp hsm).trans (le_add_of_nonneg_left (by positivity))
    · have he := hN k (by omega)
      rw [Real.dist_eq, div_sub' (pow_ne_zero k ha.ne'), abs_div, abs_of_pos (pow_pos ha k)] at he
      rw [mul_comm (a^k) L] at he
      exact ((div_lt_iff₀ (pow_pos ha _)).mp he).le.trans (le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg hb.le _)))
  let q := (1+b)/(1+a)
  have den : 0 < 1+a := by linarith
  have q0 : 0 ≤ q := div_nonneg (by linarith) den.le
  have q1 : q < 1 := (div_lt_one den).mpr (by dsimp [b]; linarith)
  have lim : Tendsto (fun n : ℕ => C*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul C
  obtain ⟨N',hN'⟩ := Metric.tendsto_atTop.mp lim (ε/2) (by positivity)
  refine ⟨N',fun n hn => ?_⟩
  have tail := hN' n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg q0 _))] at tail
  rw [Real.dist_eq, div_sub' (pow_ne_zero n den.ne'), abs_div, abs_of_pos (pow_pos den n)]
  apply (div_lt_iff₀ (pow_pos den n)).mpr
  rw [mul_comm ((1+a)^n) L]
  apply lt_of_le_of_lt (envelope f a b L (ε/2) C bound n)
  have ht : C*(1+b)^n < (ε/2)*(1+a)^n := by
    apply (div_lt_iff₀ (pow_pos den n)).mp
    simpa [q, div_pow, mul_div_assoc] using tail
  nlinarith
