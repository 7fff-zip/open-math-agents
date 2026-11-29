import OMAReductions.R_Erdos660_erdos_660_R1

/-!
# Proof of Erdos660.erdos_660.R1.H1

Given `ε > 0`, pick a natural `K ≥ 1` with `ε K ≥ 1` (e.g. `K = ⌈1/ε⌉ + 1`). The hypothesis
for this `K` gives `N` such that every admissible `P` with `n ≥ N` points has
`(K - 1) n ≤ 2 K d` where `d` is the number of distinct distances. Then
`K (2d - (1 - ε) n) ≥ (K - 1) n - K n + ε K n = ε K n - n ≥ 0`, so dividing by `K > 0`,
`(1 - ε) (n / 2) ≤ d`.
-/

namespace OMAProof.Erdos660

lemma aux {ε : ℝ} (K n d : ℕ) (hK1 : 1 ≤ K) (hKε : 1 ≤ ε * K)
    (h : (K - 1) * n ≤ 2 * K * d) : (1 - ε) * ((n : ℝ) / 2) ≤ (d : ℝ) := by
  have hR : ((K : ℝ) - 1) * n ≤ 2 * K * d := by
    have h' : (((K - 1) * n : ℕ) : ℝ) ≤ ((2 * K * d : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hK1] at h'
    linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : (n : ℝ) ≤ ε * K * n := le_mul_of_one_le_left hn0 hKε
  have key : 0 ≤ (K : ℝ) * (2 * d - (1 - ε) * n) := by nlinarith
  have := (mul_nonneg_iff_of_pos_left hKpos).1 key
  linarith

end OMAProof.Erdos660

open Filter OMAProof.Erdos660 in
theorem OMA.solution : OMA.R_Erdos660_erdos_660_R1.H1 := by
  intro hK ε hε
  obtain ⟨K, hK1, hKε⟩ : ∃ K : ℕ, 1 ≤ K ∧ 1 ≤ ε * K := by
    refine ⟨⌈1 / ε⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at h1
    push_cast
    nlinarith
  obtain ⟨N, hN⟩ := hK K hK1
  filter_upwards [eventually_ge_atTop N] with n hn P hP hpoly
  exact aux K n _ hK1 hKε (hN n hn P hP hpoly)
