import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1
import Mathlib

namespace OMAProof64205H2
open EuclideanGeometry
open scoped Classical

lemma bucket {α : Type*} (U : Finset α) (d : α → ℕ) {η : ℝ} (hη : 0 < η) (hn : 1 ≤ U.card)
    (hcap : ∀ u ∈ U, 3 * d u ≤ U.card - 1) (hlow : ∀ u ∈ U, η * (U.card : ℝ) ≤ d u) :
    ∃ W : Finset α, ∃ D : ℕ, W ⊆ U ∧ η / (⌈1 / η⌉₊ + 1) * (U.card : ℝ) ≤ (W.card : ℝ) ∧
      η / (⌈1 / η⌉₊ + 1) * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card ∧
      η / (⌈1 / η⌉₊ + 1) * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
      ∀ u ∈ W, D ≤ d u ∧ d u < 2 * D := by
  classical
  set n := U.card
  set K : ℕ := ⌈1 / η⌉₊ + 1 with hK
  have hKr : (K : ℝ) = (⌈1 / η⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hKpos : (0 : ℝ) < K := by rw [hKr]; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKr]; linarith [(by positivity : (0 : ℝ) ≤ (⌈1 / η⌉₊ : ℝ))]
  have hKη : 1 ≤ η * K := by
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    rw [hKr]; nlinarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m := ⌈η * (n : ℝ)⌉₊ with hm
  have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmd : ∀ u ∈ U, m ≤ d u := fun u hu => Nat.ceil_le.mpr (hlow u hu)
  have hmr : η * n ≤ m := Nat.le_ceil _
  have hdn : ∀ u ∈ U, d u < n := by intro u hu; have := hcap u hu; omega
  have hnm : n ≤ m * 2 ^ K := by
    have h2K : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
    have : (n : ℝ) ≤ (m : ℝ) * 2 ^ K := by
      calc (n : ℝ) ≤ (η * K) * n := by nlinarith
        _ = (η * n) * K := by ring
        _ ≤ m * 2 ^ K := mul_le_mul hmr h2K (by positivity) (by positivity)
    exact_mod_cast this
  set j : α → ℕ := fun u => Nat.log 2 (d u / m) with hjdef
  have hj : ∀ u ∈ U, m * 2 ^ j u ≤ d u ∧ d u < 2 * (m * 2 ^ j u) := by
    intro u hu
    have hq : d u / m ≠ 0 := (Nat.div_pos (hmd u hu) hmpos).ne'
    have h1 : 2 ^ j u ≤ d u / m := Nat.pow_log_le_self 2 hq
    have h2 : d u / m < 2 ^ (j u + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    constructor
    · calc m * 2 ^ j u ≤ m * (d u / m) := Nat.mul_le_mul_left _ h1
        _ ≤ d u := Nat.mul_div_le (d u) m
    · have e1 := Nat.div_add_mod (d u) m
      have e2 := Nat.mod_lt (d u) hmpos
      have h3 : d u / m + 1 ≤ 2 ^ (j u + 1) := h2
      have h4 : m * (d u / m + 1) ≤ m * 2 ^ (j u + 1) := Nat.mul_le_mul_left _ h3
      rw [pow_succ] at h4
      nlinarith
  have hjK : ∀ u ∈ U, j u < K := by
    intro u hu
    have a1 := (hj u hu).1
    have a2 := hdn u hu
    have : 2 ^ j u < 2 ^ K := by
      by_contra h
      push Not at h
      have : m * 2 ^ K ≤ m * 2 ^ (j u) := Nat.mul_le_mul_left _ h
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have hsum : n = ∑ k ∈ Finset.range K, (U.filter (fun u => j u = k)).card :=
    Finset.card_eq_sum_card_fiberwise (fun u hu => Finset.mem_range.mpr (hjK u hu))
  have hcmp : ∑ k ∈ Finset.range K, ((n : ℝ) / K) ≤
      ∑ k ∈ Finset.range K, ((U.filter (fun u => j u = k)).card : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, ← hsum]
    rw [mul_div_cancel₀ _ hKpos.ne']
  obtain ⟨k, -, hW⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (by omega)) hcmp
  set W := U.filter (fun u => j u = k) with hWdef
  have hnK : (0 : ℝ) < n / K := div_pos (by linarith) hKpos
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le hnK hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by exact_mod_cast hWpos)
  obtain ⟨hwU, hwk⟩ := Finset.mem_filter.mp hw
  have hη1 : η ≤ 1 := by
    have h1 := hlow w hwU
    have h2 : (d w : ℝ) < n := by exact_mod_cast hdn w hwU
    by_contra h; push Not at h; nlinarith
  have hDm : (m : ℝ) ≤ ((m * 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right m (by positivity)
  have hc_le : η / K ≤ η := div_le_self hη.le hK1
  have hcn : η / K * n ≤ n / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hKpos]; nlinarith
  have hKr' : (⌈1 / η⌉₊ + 1 : ℝ) = K := hKr.symm
  rw [hKr']
  refine ⟨W, m * 2 ^ k, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · have : η / K * n ≤ η * n := mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)
    linarith
  · have := (hj w hwU).1
    have := hcap w hwU
    rw [hwk] at *
    omega
  · have hD : η * (n : ℝ) ≤ ((m * 2 ^ k : ℕ) : ℝ) := hmr.trans hDm
    have e : η / K * (n : ℝ) ^ 2 = (n / K) * (η * n) := by ring
    rw [e]
    exact mul_le_mul hW hD (mul_nonneg hη.le (Nat.cast_nonneg _)) hWpos.le
  · intro u hu
    obtain ⟨huU, huk⟩ := Finset.mem_filter.mp hu
    have := hj u huU
    rw [huk] at this
    exact this

theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R1.H2 := by
  intro η hη
  refine ⟨η / (⌈1 / η⌉₊ + 1), div_pos hη (by have := Nat.cast_nonneg (α := ℝ) ⌈1 / η⌉₊; linarith), 1, ?_⟩
  intro S Q hN hcap hlow
  exact bucket S _ hη hN hcap hlow

end OMAProof64205H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1.H2 := OMAProof64205H2.main
