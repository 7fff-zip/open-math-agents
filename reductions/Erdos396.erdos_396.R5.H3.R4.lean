import OMAReductions.R_Erdos396_erdos_396_R5

/-!
# Reduction of `Erdos396.erdos_396.R5.H3`: band-wise logarithmic digit depth, square-sieve
absorption, and Mertens prime-reciprocal band tail

Target `OMA.R_Erdos396_erdos_396_R5.H3` asks for parameters `B, T, Y, R` and a subset `G ⊆ range T`
larger than the combined square-sieve loss plus digit-sieve loss over primes `B < p ≤ Y`, such
that for every `t ∈ G`, every large prime `p > Y` dividing `n (n - 1) ⋯ (n - k)` divides
`C(2n, n)` (where `n = (B!)^((k+1)^2) * (t + 1) - 1`).

Setting the prime-dependent digit depth `R p := Nat.log p T - 2` on the band `B < p ≤ Y` with
`Y ^ (u + 2) ≤ T`, we prove unconditionally:
1. Per-prime digit-sieve bound (`digit_term_le`): for every prime `p ≥ 3` with `p ^ (u + 2) ≤ T`
   (`2 ≤ u`), `((T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ (R p) : ℝ) ≤ 2 * T * ((2 / 3) ^ (R p) / p)`,
   absorbing both the main term `T / p^(R p + 1)` and the `+ 1` remainder using `p ^ (R p + 2) ≤ T`.
2. Square-sieve absorption (`square_sieve_bound`): taking `B = 8 * c * (k + 1) + 2` and
   `T ≥ 64 * c^2 * (k + 1)^2 * (B!)^((k+1)^2) + 16 * c * (k + 1)`, the entire square-sieve term
   `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` is bounded by `(5 / 16) * (T / c)`.

This splits `R5.H3` cleanly into:
- `H1`: Mertens prime-reciprocal tail bound: for every `ε > 0`, there exists `u ≥ 2` such that
  whenever `3 ≤ B`, `1 ≤ T`, and `Y ^ (u + 2) ≤ T`,
  `∑ p ∈ (Ioc B Y).filter Nat.Prime, (2 / 3) ^ (Nat.log p T - 2) / p ≤ ε`.
- `H2`: positive-density large-prime carry core (free of `R`, square-sieve, and digit-sieve terms):
  for each `k`, there is `c > 0` such that for every `B ≥ 3` (`k < B`) and `u ≥ 2`, there exist
  `T, Y` with `Y ^ (u + 2) ≤ T` and a set `G ⊆ range T` of size `> T / c` avoiding large-prime
  failures `p > Y`.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R4

open Finset OMA.R_Erdos396_erdos_396_R5

/-- Mertens band-tail bound: with `R p = Nat.log p T - 2`, the prime-reciprocal sum weighted by
`(2 / 3) ^ (R p)` over primes `B < p ≤ Y` with `Y ^ (u + 2) ≤ T` can be made arbitrarily small by
choosing `u` sufficiently large, uniformly in `B, T, Y`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ, 2 ≤ u ∧ ∀ B T Y : ℕ, 3 ≤ B → 1 ≤ T → Y ^ (u + 2) ≤ T →
    (∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ ε

/-- Core: positive-density large-prime carry survival on the explicit progression
`n = (B!)^((k + 1)^2) * (t + 1) - 1`, with no square-sieve or digit-sieve loss terms remaining. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧
    ∀ B : ℕ, 3 ≤ B → k < B →
      ∀ u : ℕ, 2 ≤ u →
        ∃ T Y : ℕ, 1 ≤ T ∧ Y ^ (u + 2) ≤ T ∧
          64 * c ^ 2 * (k + 1) ^ 2 * (B.factorial ^ ((k + 1) ^ 2)) + 16 * c * (k + 1) ≤ T ∧
          ∃ G : Finset ℕ, G ⊆ Finset.range T ∧ T / c < G.card ∧
            ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
              let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
              p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom

/-- Per-prime digit-sieve bound for `R p = Nat.log p T - 2` when `p ≥ 3` and `p ^ 4 ≤ T`. -/
theorem digit_term_le {T p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hT : 1 ≤ T)
    (hlog2 : 2 ≤ Nat.log p T) :
    (((T / p ^ ((Nat.log p T - 2) + 1) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 2) : ℕ) : ℝ) ≤
      2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
  set r := Nat.log p T - 2 with hr_def
  have hr2 : r + 2 = Nat.log p T := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hhalf_nat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hR : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  have hpow_half : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf r
  have hpow_le_T : p ^ (r + 2) ≤ T := by
    rw [hr2]
    exact Nat.pow_log_le_self p (by omega)
  have hpow_le_TR : (p : ℝ) ^ r * (p : ℝ) ≤ (T : ℝ) := by
    have h1 : p ^ r * p ≤ p ^ (r + 2) := by
      rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
      exact Nat.le_mul_of_pos_right (p ^ r * p) (by omega : 0 < p)
    have h2 : p ^ r * p ≤ T := h1.trans hpow_le_T
    exact_mod_cast h2
  have hdiv_le : ((T / p ^ (r + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (r + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self T (p ^ (r + 1))
  have hterm1 : ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤
      (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    calc ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ ((T : ℝ) / (p : ℝ) ^ (r + 1)) * ((2 / 3 : ℝ) ^ r * (p : ℝ) ^ r) :=
          mul_le_mul hdiv_le hpow_half (by positivity) (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
          rw [pow_succ]
          field_simp [ne_of_gt hp_pos]
  have hterm2 : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    have hpr : (p : ℝ) ^ r ≤ (T : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hpow_le_TR
    calc ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := hpow_half
      _ ≤ (2 / 3 : ℝ) ^ r * ((T : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by ring
  have hcast :
      (((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r : ℕ) : ℝ) =
      ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) +
        ((((p + 1) / 2) ^ r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith

/-- Square-sieve absorption bound for `B = 8 * c * (k + 1) + 2`. -/
theorem square_sieve_bound {k c M T : ℕ} (hc : 0 < c)
    (hT : 64 * c ^ 2 * (k + 1) ^ 2 * M + 16 * c * (k + 1) ≤ T) :
    (((k + 1) * (T / (8 * c * (k + 1) + 2) + Nat.sqrt (M * T) + 1) : ℕ) : ℝ) ≤
      (5 / 16 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h1_nat : 8 * c * ((k + 1) * (T / (8 * c * (k + 1) + 2))) ≤ T := by
    calc 8 * c * ((k + 1) * (T / (8 * c * (k + 1) + 2)))
        = (8 * c * (k + 1)) * (T / (8 * c * (k + 1) + 2)) := by ring
      _ ≤ (8 * c * (k + 1) + 2) * (T / (8 * c * (k + 1) + 2)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := Nat.mul_div_le T _
  have h1 : (((k + 1) * (T / (8 * c * (k + 1) + 2)) : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
    have hR : (8 : ℝ) * (c : ℝ) * (((k + 1) * (T / (8 * c * (k + 1) + 2)) : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast h1_nat
    rw [show (1 / 8 : ℝ) * ((T : ℝ) / (c : ℝ)) = (T : ℝ) / (8 * (c : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have h2_sq : (8 * c * (k + 1) * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
    calc (8 * c * (k + 1) * Nat.sqrt (M * T)) ^ 2
        = 64 * c ^ 2 * (k + 1) ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ 64 * c ^ 2 * (k + 1) ^ 2 * (M * T) :=
          Nat.mul_le_mul_left _ (Nat.sqrt_le (M * T))
      _ = (64 * c ^ 2 * (k + 1) ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right T (by omega)
      _ = T ^ 2 := by ring
  have h2_nat : 8 * c * ((k + 1) * Nat.sqrt (M * T)) ≤ T := by
    by_contra hlt
    have hgt : T < 8 * c * (k + 1) * Nat.sqrt (M * T) := by
      have : 8 * c * ((k + 1) * Nat.sqrt (M * T)) = 8 * c * (k + 1) * Nat.sqrt (M * T) := by ring
      omega
    have hsq_lt : T ^ 2 < (8 * c * (k + 1) * Nat.sqrt (M * T)) ^ 2 := by
      simpa only [sq] using Nat.mul_lt_mul'' hgt hgt
    omega
  have h2 : (((k + 1) * Nat.sqrt (M * T) : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
    have hR : (8 : ℝ) * (c : ℝ) * (((k + 1) * Nat.sqrt (M * T) : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast h2_nat
    rw [show (1 / 8 : ℝ) * ((T : ℝ) / (c : ℝ)) = (T : ℝ) / (8 * (c : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have h3_nat : 16 * c * (k + 1) ≤ T := by omega
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
    have hR : (16 : ℝ) * (c : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast h3_nat
    rw [show (1 / 16 : ℝ) * ((T : ℝ) / (c : ℝ)) = (T : ℝ) / (16 * (c : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have hsplit :
      (((k + 1) * (T / (8 * c * (k + 1) + 2) + Nat.sqrt (M * T) + 1) : ℕ) : ℝ) =
      (((k + 1) * (T / (8 * c * (k + 1) + 2)) : ℕ) : ℝ) +
      (((k + 1) * Nat.sqrt (M * T) : ℕ) : ℝ) +
      ((k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hsplit]
  linarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5.H3 := by
  intro h1 h2 k
  obtain ⟨c, hc, hcore⟩ := h2 k
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hεpos : (0 : ℝ) < 1 / (8 * (c : ℝ) * ((k + 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨u, hu2, hmert⟩ := h1 (1 / (8 * (c : ℝ) * ((k + 1 : ℕ) : ℝ))) hεpos
  let B : ℕ := 8 * c * (k + 1) + 2
  have hB3 : 3 ≤ B := by
    dsimp only [B]
    have h1 : 1 ≤ 8 * c * (k + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hc) (Nat.succ_pos k)
    omega
  have hB2 : 2 ≤ B := by omega
  have hkB : k < B := by
    dsimp only [B]
    have h1 : k + 1 ≤ 8 * c * (k + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hc)
    omega
  obtain ⟨T, Y, hT1, hYT, hTbig, G, hGT, hGcard, hGgood⟩ := hcore B hB3 hkB u hu2
  let R : ℕ → ℕ := fun p => Nat.log p T - 2
  refine ⟨B, hB2, hkB, T, Y, R, G, hGT, ?_, hGgood⟩
  have hsq := square_sieve_bound (k := k) (c := c) (M := B.factorial ^ ((k + 1) ^ 2)) (T := T) hc hTbig
  have hdig_sum :
      ((∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ) ≤
      2 * (T : ℝ) * (1 / (8 * (c : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (((T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP : p.Prime := (Finset.mem_filter.mp hp).2
          have hpB : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hpY : p ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          have hp3 : 3 ≤ p := by omega
          have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hpY (u + 2)).trans hYT
          have hlog : 2 ≤ Nat.log p T := by
            have := Nat.le_log_of_pow_le hpP.one_lt hpow
            omega
          exact digit_term_le hpP hp3 hT1 hlog
      _ = 2 * (T : ℝ) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (T : ℝ) * (1 / (8 * (c : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmert B T Y hB3 hT1 hYT) (by positivity)
  have hdig :
      (((k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
    rw [Nat.cast_mul]
    calc ((k + 1 : ℕ) : ℝ) * ((∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) * (2 * (T : ℝ) * (1 / (8 * (c : ℝ) * ((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hdig_sum (by positivity)
      _ = (1 / 4 : ℝ) * ((T : ℝ) / (c : ℝ)) := by
          field_simp [ne_of_gt hcpos, ne_of_gt hkpos]
          ring
  have hGgt : (T : ℝ) / (c : ℝ) < (G.card : ℝ) := by
    rw [div_lt_iff₀ hcpos]
    have hnat : T < G.card * c := by
      have hdiv := Nat.div_add_mod T c
      have hmod := Nat.mod_lt T hc
      have hle : T / c + 1 ≤ G.card := hGcard
      have hmul : (T / c + 1) * c ≤ G.card * c := Nat.mul_le_mul_right c hle
      have hexp : c * (T / c) + c = (T / c + 1) * c := by ring
      omega
    exact_mod_cast hnat
  have htotal :
      (((k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
        (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p : ℕ) : ℝ) < (G.card : ℝ) := by
    rw [Nat.cast_add]
    have hTc : (0 : ℝ) ≤ (T : ℝ) / (c : ℝ) := by positivity
    linarith only [hsq, hdig, hGgt, hTc]
  exact_mod_cast htotal

end OMA.R_Erdos396_erdos_396_R5_H3_R4
