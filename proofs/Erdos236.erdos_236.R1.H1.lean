import OMAReductions.R_Erdos236_erdos_236_R1

/-!
# Proof of Erdos236.erdos_236.R1.H1

For `k ≤ log₂ n`, `n - 2^k` is prime iff `n = p + 2^k` for a prime `p` (if `2^k > n` the
truncated difference is `0`, which is not prime). Hence `f n` equals the cardinality appearing
in the hypothesis. Given `c > 0`, choose a natural `K ≥ 1` with `c · log 2 · K ≥ 1`. For
`n ≥ N(K)` the hypothesis gives `K · f n ≤ L := ⌊log₂ n⌋`, and `2^L ≤ n` gives
`L · log 2 ≤ log n`. Therefore
`f n ≤ c log 2 · K · f n ≤ c log 2 · L ≤ c log n`, which is the little-o bound.
-/

namespace OMAProof.Erdos236

open Filter Asymptotics

open scoped Classical in
lemma f_eq (n : ℕ) : Erdos236.f n =
    ((Finset.range (Nat.log 2 n + 1)).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card := by
  have hP : ∀ k, (∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n) ↔ Nat.Prime (n - 2 ^ k) := by
    intro k
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro h
      refine ⟨n - 2 ^ k, h, ?_⟩
      have : 2 ^ k ≤ n := by
        by_contra hc
        push Not at hc
        rw [Nat.sub_eq_zero_of_le hc.le] at h
        exact Nat.not_prime_zero h
      omega
  unfold Erdos236.f
  rw [Nat.log2_eq_log_two, Finset.filter_congr (fun k _ => hP k)]
  simp only [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
    Multiset.filter_coe, Multiset.coe_card]

end OMAProof.Erdos236

open Filter Asymptotics OMAProof.Erdos236 in
theorem OMA.solution : OMA.R_Erdos236_erdos_236_R1.H1 := by
  intro hK
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < c * Real.log 2 := mul_pos hc hl2
  obtain ⟨K, hK1, hKc⟩ : ∃ K : ℕ, 1 ≤ K ∧ 1 ≤ c * Real.log 2 * K := by
    refine ⟨⌈1 / (c * Real.log 2)⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (1 / (c * Real.log 2))
    rw [div_le_iff₀ hpos] at h1
    push_cast
    nlinarith
  obtain ⟨N, hN⟩ := hK K hK1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hb := hN n hnN
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg hlogn]
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rwa [Real.log_pow] at this
  have hb' : (K : ℝ) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    rw [f_eq n]
    exact_mod_cast hb
  have hf0 : (0 : ℝ) ≤ Erdos236.f n := Nat.cast_nonneg _
  have e1 : c * ((Nat.log 2 n : ℝ) * Real.log 2) ≤ c * Real.log n :=
    mul_le_mul_of_nonneg_left hL hc.le
  have e2 : c * Real.log 2 * ((K : ℝ) * Erdos236.f n) ≤ c * Real.log 2 * (Nat.log 2 n : ℝ) :=
    mul_le_mul_of_nonneg_left hb' hpos.le
  have e3 : (Erdos236.f n : ℝ) ≤ c * Real.log 2 * K * Erdos236.f n :=
    le_mul_of_one_le_left hf0 hKc
  nlinarith
