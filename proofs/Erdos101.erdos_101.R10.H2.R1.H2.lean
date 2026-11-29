import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1.H2 := by
  intro η hη
  set K : ℕ := ⌈1 / η⌉₊ + 1 with hK
  have hKr : (K : ℝ) = (⌈1 / η⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hKpos : (0 : ℝ) < K := by rw [hKr]; positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_pos _
  have hKη : 1 ≤ η * K := by
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    rw [hKr]; nlinarith
  refine ⟨η / K, div_pos hη hKpos, 1, fun U C hn hcap hlow => ?_⟩
  let d (u : Fin 3 → ℝ) := (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card
  set n := U.card
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m := ⌈η * (n : ℝ)⌉₊
  have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmr : η * n ≤ m := Nat.le_ceil _
  have hdn : ∀ u ∈ U, d u < n := fun u hu => by have := hcap u hu; dsimp only [d]; omega
  have hnm : n ≤ m * 2 ^ K := by
    have h2K : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    exact_mod_cast (calc (n : ℝ) ≤ η * K * n := by nlinarith
      _ = η * n * K := by ring
      _ ≤ m * 2 ^ K := mul_le_mul hmr h2K (by positivity) (by positivity))
  let j u := Nat.log 2 (d u / m)
  have hj : ∀ u ∈ U, m * 2 ^ j u ≤ d u ∧ d u < 2 * (m * 2 ^ j u) := fun u hu => by
    have hq : d u / m ≠ 0 := (Nat.div_pos (Nat.ceil_le.mpr (hlow u hu)) hmpos).ne'
    refine ⟨(Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq)).trans (Nat.mul_div_le _ _), ?_⟩
    have h2 : d u / m + 1 ≤ 2 ^ (j u + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d u / m)
    have h4 := Nat.mul_le_mul_left m h2
    rw [pow_succ] at h4
    nlinarith [Nat.div_add_mod (d u) m, Nat.mod_lt (d u) hmpos]
  have hjK : ∀ u ∈ U, j u < K := fun u hu => by
    refine (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ?_
    by_contra! h
    have := Nat.mul_le_mul_left m h
    have := (hj u hu).1; have := hdn u hu; omega
  have hsum : n = ∑ k ∈ range K, (U.filter (fun u => j u = k)).card :=
    card_eq_sum_card_fiberwise fun u hu => mem_range.mpr (hjK u hu)
  obtain ⟨k, -, hW⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (show ∑ _k ∈ range K, ((n : ℝ) / K) ≤ ∑ k ∈ range K, ((U.filter (fun u => j u = k)).card : ℝ) by
      rw [sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum, ← hsum, mul_div_cancel₀ _ hKpos.ne'])
  set W := U.filter (fun u => j u = k)
  have hWpos : (0 : ℝ) < W.card := (div_pos (by linarith) hKpos).trans_le hW
  obtain ⟨w, hw⟩ := card_pos.mp (by exact_mod_cast hWpos)
  obtain ⟨hwU, hwk⟩ := mem_filter.mp hw
  have hη1 : η ≤ 1 := by
    have := hlow w hwU; have : (d w : ℝ) < n := by exact_mod_cast hdn w hwU
    dsimp only [d] at *; by_contra! h; nlinarith
  have hDm : η * n ≤ ((m * 2 ^ k : ℕ) : ℝ) :=
    hmr.trans (by exact_mod_cast Nat.le_mul_of_pos_right m (Nat.two_pow_pos k))
  have hc_le : η / K ≤ η := div_le_self hη.le hK1
  have hcn : η / K * n ≤ n / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hKpos]; nlinarith
  refine ⟨W, m * 2 ^ k, filter_subset _ _, by linarith,
    (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hDm, ?_, ?_, fun u hu => ?_⟩
  · have a1 := (hj w hwU).1; have a2 := hcap w hwU; rw [hwk] at a1; dsimp only [d] at a1; omega
  · rw [show η / K * (n : ℝ) ^ 2 = n / K * (η * n) by ring]
    exact mul_le_mul hW hDm (mul_nonneg hη.le (Nat.cast_nonneg _)) hWpos.le
  · obtain ⟨huU, rfl⟩ := mem_filter.mp hu; exact hj u huU
