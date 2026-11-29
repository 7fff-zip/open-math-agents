import OMAStatements.S_mo_418348
import Mathlib

open Filter OMA.S_mo_418348
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_418348.main := by
  intro V E w p hw hp L
  let S := weightSum w p
  have spos (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg (fun i _ => (hw _ _ (hp i)).le)
  have smono : Monotone S := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    exact fun i _ _ => (hw _ _ (hp i)).le
  change Tendsto (fun n : ℕ => S n / n) atTop (𝓝 L) ↔ _
  constructor
  · intro h
    simpa [Function.comp_def, S] using h.comp (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0))
  intro h
  change Tendsto (fun k : ℕ => S (k ^ 2) / (k : ℝ) ^ 2) atTop (𝓝 L) at h
  have r := (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  have lo : Tendsto (fun k : ℕ => S (k^2) / ((k : ℝ) + 1)^2) atTop (𝓝 L) := by
    have hh := h.mul r
    rw [one_pow, mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp <;> ring
  have hi : Tendsto (fun k : ℕ => S ((k+1)^2) / (k : ℝ)^2) atTop (𝓝 L) := by
    have hh := (h.comp (tendsto_add_atTop_nat 1)).div r (by norm_num)
    rw [one_pow, div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    try dsimp [Function.comp_def]
    try push_cast
    field_simp <;> ring
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k^2)] with n hn
    exact Nat.le_sqrt'.2 hn
  apply (lo.comp hsqrt).squeeze' (hi.comp hsqrt)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    try dsimp [Function.comp_def]
    apply div_le_div₀ (spos n) (smono (Nat.sqrt_le' n)) (by positivity)
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  · filter_upwards [hsqrt.eventually_ge_atTop 1] with n hn
    try dsimp [Function.comp_def]
    apply div_le_div₀ (spos _) (smono (Nat.lt_succ_sqrt' n).le) (by positivity)
    exact_mod_cast Nat.sqrt_le' n
