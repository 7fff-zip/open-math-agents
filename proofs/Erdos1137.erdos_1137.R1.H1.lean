import OMAReductions.R_Erdos1137_erdos_1137_R1

/-!
# Proof of Erdos1137.erdos_1137.R1.H1

Write `S₁(x) = max_{n<x} g(n) g(n-1)` and `S₂(x) = max_{n<x} g(n)` for the prime gaps `g`.
Given `ε > 0`, choose a natural `K ≥ 1` with `K ε > 1`. The hypothesis gives `X` such that
for `x ≥ X` there is `m < x` with `K g(n) g(n-1) ≤ g(m)^2` for all `n < x`; hence
`K S₁(x) ≤ g(m)^2 ≤ S₂(x)^2`. If `S₂(x) = 0` the ratio `S₁/S₂²` is `0`; otherwise it is at
most `1/K < ε`. The ratio is nonnegative, so it tends to `0`.
-/

namespace OMAProof.Erdos1137

lemma ratio_le {a b K : ℕ} (hK : 1 ≤ K) (h : K * a ≤ b ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hKε : 1 < ε * K) : |(a : ℝ) / (b : ℝ) ^ 2 - 0| < ε := by
  rw [sub_zero, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp [hε]
  · have hbR : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    have hR : (K : ℝ) * a ≤ (b : ℝ) ^ 2 := by exact_mod_cast h
    rw [div_lt_iff₀ hbR]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    nlinarith

end OMAProof.Erdos1137

open Filter Finset OMAProof.Erdos1137 in
theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1.H1 := by
  intro hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK1, hKε⟩ : ∃ K : ℕ, 1 ≤ K ∧ 1 < ε * K := by
    refine ⟨⌈1 / ε⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at h1
    push_cast
    nlinarith
  obtain ⟨X, hX⟩ := hK K hK1
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨m, hm, hall⟩ := hX x hx
  have hKpos : 0 < K := hK1
  have h1 : (range x).sup (fun n => primeGap n * primeGap (n - 1)) ≤ primeGap m ^ 2 / K :=
    Finset.sup_le fun n hn => (Nat.le_div_iff_mul_le hKpos).2 (by
      rw [mul_comm]; exact hall n (mem_range.1 hn))
  have h2 : primeGap m ≤ (range x).sup primeGap := Finset.le_sup (f := primeGap) (mem_range.2 hm)
  have h3 : K * (range x).sup (fun n => primeGap n * primeGap (n - 1)) ≤
      ((range x).sup primeGap) ^ 2 :=
    calc K * (range x).sup (fun n => primeGap n * primeGap (n - 1))
        ≤ K * (primeGap m ^ 2 / K) := Nat.mul_le_mul_left K h1
      _ ≤ primeGap m ^ 2 := Nat.mul_div_le _ _
      _ ≤ ((range x).sup primeGap) ^ 2 := Nat.pow_le_pow_left h2 2
  rw [Real.dist_eq]
  exact ratio_le hK1 h3 hε hKε
