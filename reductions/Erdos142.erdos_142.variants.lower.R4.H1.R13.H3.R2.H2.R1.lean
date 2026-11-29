import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2
import Mathlib

/-!
# From qualitative Szemerédi and sublinear log-log halving density increment to prime-field saving

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2` (saving beyond one logarithm for
`k`-AP-free subsets of `ZMod p`, `k ≥ 3`) to two standard components:

1. `H1` (Szemerédi's qualitative theorem): for every `k ≥ 3` and `ε > 0`, every `k`-AP-free subset
   of `[1, N]` has density at most `ε` for all sufficiently large `N`.
2. `H2` (Sublinear log-log halving density increment): for every `k ≥ 3`, there exists `θ ∈ (0, 1)`
   such that every nonempty `k`-AP-free subset `S ⊆ [1, N]` with log-density parameter
   `p = max 2 (log (2 N / |S|)) > T` and `L * p ^ θ ≤ log (log N)` admits a subprogression of
   length `M ≥ 2` on which the pullback halves `p` while losing at most `D * p ^ θ` in `log (log N)`.

Given a `k`-AP-free `E ⊆ ZMod p` with `|E| > p / (log p)^2`, we lift `E` to a `k`-AP-free subset
`S ⊆ [1, p]` of the same cardinality, iterate `H2` by telescoping the geometric series
`∑ (p₀ / 2^t)^θ ≤ p₀^θ / (1 - 2^(-θ))` until the log-density parameter drops to `T₁ = max 2 T`,
and obtain a contradiction with `H1` since `p₀^θ = o(log (log p))` keeps `log (log M) → ∞`.
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R1

open Filter Real Finset

/-- Qualitative Szemerédi theorem: for every `k ≥ 3` and `ε > 0`, every `k`-AP-free subset
of `[1, N]` has density at most `ε` for all sufficiently large `N`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ ε * (N : ℝ)

/-- Quantitative halving density increment with sublinear log-log length loss (`0 < θ < 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ θ D L T : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < D ∧
      ∀ (N : ℕ) (S : Finset ℕ),
        2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → L * p ^ θ ≤ Real.log (Real.log (N : ℝ)) →
        ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
          let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
          0 < U.card ∧ p' ≤ p / 2 ∧
            Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * p ^ θ

/-- Lifting a `k`-AP-free subset of `ZMod p` via `z ↦ z.val + 1` preserves cardinality
and `k`-AP-freeness inside `[1, p]`. -/
lemma lift_zmod_apFree {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) {E : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    let S := E.image (fun z : ZMod p => z.val + 1)
    S ⊆ Finset.Icc 1 p ∧ S.card = E.card ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have : NeZero p := ⟨hp.ne'⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt z⟩
  · refine Finset.card_image_of_injective E ?_
    intro x y hxy
    exact ZMod.val_injective p (Nat.succ.inj hxy)
  · rintro ⟨a, d, hd, hmem⟩
    have h0 : a ∈ E.image (fun z : ZMod p => z.val + 1) := by
      simpa using hmem 0 (by omega)
    have h1 : a + d ∈ E.image (fun z : ZMod p => z.val + 1) := by
      simpa using hmem 1 (by omega)
    obtain ⟨z0, _, hz0⟩ := Finset.mem_image.mp h0
    obtain ⟨z1, _, hz1⟩ := Finset.mem_image.mp h1
    have hz0lt : z0.val < p := ZMod.val_lt z0
    have hz1lt : z1.val < p := ZMod.val_lt z1
    have hdp : d < p := by omega
    have hdne : (d : ZMod p) ≠ 0 := by
      intro hdz
      have hval := congrArg ZMod.val hdz
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    refine hfree ⟨(a : ZMod p) - 1, (d : ZMod p), hdne, fun i hi => ?_⟩
    obtain ⟨zi, hziE, hzieq⟩ := Finset.mem_image.mp (hmem i hi)
    have hcast : (zi : ZMod p) + 1 = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      have hc := congrArg (fun n : ℕ => (n : ZMod p)) hzieq
      simpa [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using hc
    have hzieq' : zi = ((a : ZMod p) - 1) + (i : ZMod p) * (d : ZMod p) := by
      calc zi = ((zi : ZMod p) + 1) - 1 := by ring
        _ = ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) - 1 := by rw [hcast]
        _ = ((a : ZMod p) - 1) + (i : ZMod p) * (d : ZMod p) := by ring
    rwa [← hzieq']

/-- Pulling back a `k`-AP-free set along an arithmetic progression preserves `k`-AP-freeness. -/
lemma pullback_apFree {k a q M : ℕ} {S : Finset ℕ} (hq : 0 < q)
    (hfree : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S) :
    ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i < k,
      b + i * e ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S) := by
  rintro ⟨b, e, he, hmem⟩
  by_cases hk0 : k = 0
  · exact hfree ⟨a, 1, Nat.one_pos, fun i hi => (Nat.not_lt_zero i (hk0 ▸ hi)).elim⟩
  have hb1 : 1 ≤ b := by
    have h0 := Finset.mem_filter.mp (hmem 0 (Nat.pos_of_ne_zero hk0))
    simpa using (Finset.mem_Icc.mp h0.1).1
  refine hfree ⟨a + (b - 1) * q, e * q, Nat.mul_pos he hq, fun i hi => ?_⟩
  have hmi := (Finset.mem_filter.mp (hmem i hi)).2
  have hrew : a + (b - 1) * q + i * (e * q) = a + (b + i * e - 1) * q := by
    have hsub : b + i * e - 1 = (b - 1) + i * e := by omega
    rw [hsub, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rwa [hrew]

/-- Iterating the halving density increment telescopes the geometric series of `p ^ θ` losses
until the log-density parameter drops below `max 2 T`. -/
lemma iterate_halving {k : ℕ} {θ D L T : ℝ}
    (hθ0 : 0 < θ) (_hθ1 : θ < 1) (hD : 0 < D)
    (hstep : ∀ (N : ℕ) (S : Finset ℕ),
      2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T < p → L * p ^ θ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
        let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ p' ≤ p / 2 ∧
          Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * p ^ θ) :
    let T₁ := max 2 T
    let C := D / (1 - (2 : ℝ) ^ (-θ))
    ∀ (n : ℕ) (N : ℕ) (S : Finset ℕ),
      2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      p ≤ (2 : ℝ) ^ n * T₁ →
      (max L 0 + C) * p ^ θ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (M : ℕ) (U : Finset ℕ),
        2 ≤ M ∧ U ⊆ Finset.Icc 1 M ∧ 0 < U.card ∧
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ U) ∧
        max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) ≤ T₁ ∧
        Real.log (Real.log (N : ℝ)) - C * p ^ θ ≤ Real.log (Real.log (M : ℝ)) := by
  intro T₁ C
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hθ0)
    simpa using h
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-θ) := sub_pos.mpr h2pow_lt
  have hC_pos : 0 < C := div_pos hD hden_pos
  have hCD : D + C * (2 : ℝ) ^ (-θ) = C := by
    dsimp only [C]
    field_simp [hden_pos.ne']
    ring
  intro n
  induction n with
  | zero =>
    intro N S hN2 hS hSpos hfree p hp hlog
    refine ⟨N, S, hN2, hS, hSpos, hfree, by simpa only [pow_zero, one_mul] using hp, ?_⟩
    have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left 2 _)
    have hCp : 0 ≤ C * p ^ θ := mul_nonneg hC_pos.le (Real.rpow_nonneg hp0 θ)
    linarith
  | succ n ih =>
    intro N S hN2 hS hSpos hfree p hp hlog
    by_cases hpT : p ≤ T₁
    · refine ⟨N, S, hN2, hS, hSpos, hfree, hpT, ?_⟩
      have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left 2 _)
      have hCp : 0 ≤ C * p ^ θ := mul_nonneg hC_pos.le (Real.rpow_nonneg hp0 θ)
      linarith
    · have hpT' : T₁ < p := lt_of_not_ge hpT
      have hTp : T < p := lt_of_le_of_lt (le_max_right 2 T) hpT'
      have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left 2 _)
      have hpθ_nonneg : 0 ≤ p ^ θ := Real.rpow_nonneg hp0 θ
      have hLp : L * p ^ θ ≤ Real.log (Real.log (N : ℝ)) := by
        have h1 : L * p ^ θ ≤ (max L 0 + C) * p ^ θ :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) hpθ_nonneg
        exact h1.trans hlog
      obtain ⟨a, q, M₁, hq, hM₁2, _, hU₁pos, hp'le, hlogM₁⟩ :=
        hstep N S hN2 hS hSpos hfree hTp hLp
      set U₁ := (Finset.Icc 1 M₁).filter (fun i => a + (i - 1) * q ∈ S)
      set p' := max 2 (Real.log (2 * (M₁ : ℝ) / (U₁.card : ℝ)))
      have hU₁sub : U₁ ⊆ Finset.Icc 1 M₁ := Finset.filter_subset _ _
      have hU₁free : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ U₁ :=
        pullback_apFree hq hfree
      have hp'bd : p' ≤ (2 : ℝ) ^ n * T₁ := by
        have hpow : (2 : ℝ) ^ (n + 1) * T₁ = 2 * ((2 : ℝ) ^ n * T₁) := by ring
        linarith
      have hp'0 : 0 ≤ p' := le_trans (by norm_num) (le_max_left 2 _)
      have hhalf_rpow : (p / 2) ^ θ = (2 : ℝ) ^ (-θ) * p ^ θ := by
        rw [div_eq_mul_inv, Real.mul_rpow hp0 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm]
      have hp'θ_le_half : p' ^ θ ≤ (2 : ℝ) ^ (-θ) * p ^ θ := by
        rw [← hhalf_rpow]
        exact Real.rpow_le_rpow hp'0 hp'le hθ0.le
      have hp'θ_le : p' ^ θ ≤ p ^ θ :=
        hp'θ_le_half.trans (by
          calc (2 : ℝ) ^ (-θ) * p ^ θ ≤ 1 * p ^ θ :=
                mul_le_mul_of_nonneg_right h2pow_lt.le hpθ_nonneg
            _ = p ^ θ := one_mul _)
      have hlogM₁' : (max L 0 + C) * p' ^ θ ≤ Real.log (Real.log (M₁ : ℝ)) := by
        have h1 : max L 0 * p' ^ θ ≤ max L 0 * p ^ θ :=
          mul_le_mul_of_nonneg_left hp'θ_le (le_max_right L 0)
        have h2 : C * p' ^ θ ≤ C * ((2 : ℝ) ^ (-θ) * p ^ θ) :=
          mul_le_mul_of_nonneg_left hp'θ_le_half hC_pos.le
        have h3 : (D + C * (2 : ℝ) ^ (-θ)) * p ^ θ = C * p ^ θ := by rw [hCD]
        nlinarith
      obtain ⟨M, U, hM2, hUsub, hUpos, hUfree, hUpT, hlogM⟩ :=
        ih M₁ U₁ hM₁2 hU₁sub hU₁pos hU₁free hp'bd hlogM₁'
      refine ⟨M, U, hM2, hUsub, hUpos, hUfree, hUpT, ?_⟩
      have h2 : C * p' ^ θ ≤ C * ((2 : ℝ) ^ (-θ) * p ^ θ) :=
        mul_le_mul_of_nonneg_left hp'θ_le_half hC_pos.le
      have h3 : (D + C * (2 : ℝ) ^ (-θ)) * p ^ θ = C * p ^ θ := by rw [hCD]
      nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2.H2 := by
  intro hszem hinc k hk
  obtain ⟨θ, D, L, T, hθ0, hθ1, hD, hstep⟩ := hinc k hk
  set T₁ := max 2 T
  have hT₁2 : 2 ≤ T₁ := le_max_left 2 T
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hθ0)
    simpa using h
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-θ) := sub_pos.mpr h2pow_lt
  set C := D / (1 - (2 : ℝ) ^ (-θ))
  have hC_pos : 0 < C := div_pos hD hden_pos
  set K := max L 0 + C
  have hK_pos : 0 < K := by linarith [le_max_right L 0]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hszem k hk (Real.exp (-T₁)) (Real.exp_pos (-T₁)))
  refine ⟨1, by norm_num, ?_⟩
  have hloglog : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun p : ℕ => (Real.log (Real.log (p : ℝ))) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ1)).comp hloglog
  set B₀ : ℝ := max (max 2 (Real.log 2)) (2 * (Real.log (Real.log ((max M₀ 2 : ℕ) : ℝ)) + 1))
  filter_upwards
    [eventually_ge_atTop 16,
     hloglog.eventually_ge_atTop B₀,
     hpow.eventually_ge_atTop (2 * K * (3 : ℝ) ^ θ)]
    with p hp16 hll_ge hpow_ge hpPrime E hEfree
  by_contra! hgt
  have hp_pos : 0 < p := by omega
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hEpos : 0 < E.card := by
    by_contra h0
    have hEz : E.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hEz, Nat.cast_zero] at hgt
    have : (0 : ℝ) < (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by positivity
    linarith
  obtain ⟨hSsub, hScard, hSfree⟩ := lift_zmod_apFree (by omega : 2 ≤ k) hp_pos hEfree
  set S := E.image (fun z : ZMod p => z.val + 1)
  have hSpos : 0 < S.card := by rw [hScard]; exact hEpos
  set ll := Real.log (Real.log (p : ℝ))
  have hll2 : 2 ≤ ll := le_trans (le_trans (le_max_left 2 _) (le_max_left _ _)) hll_ge
  have hll_pos : 0 < ll := by linarith
  have hlog2_le : Real.log 2 ≤ ll := le_trans (le_trans (le_max_right 2 _) (le_max_left _ _)) hll_ge
  set p₀ := max 2 (Real.log (2 * (p : ℝ) / (S.card : ℝ)))
  have hp₀_le : p₀ ≤ 3 * ll := by
    refine max_le (by linarith) ?_
    have hSreal : (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) < (S.card : ℝ) := by
      rwa [hScard]
    have hpow2 : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) = Real.log (p : ℝ) ^ (2 : ℕ) := by
      rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2] at hSreal
    have hdiv_lt : 2 * (p : ℝ) / (S.card : ℝ) < 2 * Real.log (p : ℝ) ^ (2 : ℕ) := by
      have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
      have hlp2 : 0 < Real.log (p : ℝ) ^ (2 : ℕ) := by positivity
      rw [div_lt_iff₀ hSposR]
      have hmul : (p : ℝ) < (S.card : ℝ) * Real.log (p : ℝ) ^ (2 : ℕ) :=
        (div_lt_iff₀ hlp2).mp hSreal
      nlinarith
    have hlog_le : Real.log (2 * (p : ℝ) / (S.card : ℝ)) ≤
        Real.log (2 * Real.log (p : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by positivity) hdiv_lt.le
    have hlog_eq : Real.log (2 * Real.log (p : ℝ) ^ (2 : ℕ)) =
        Real.log 2 + 2 * ll := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    linarith
  have hp₀_nonneg : 0 ≤ p₀ := le_trans (by norm_num) (le_max_left 2 _)
  have hKp₀ : K * p₀ ^ θ ≤ ll / 2 := by
    have h1 : p₀ ^ θ ≤ (3 * ll) ^ θ := Real.rpow_le_rpow hp₀_nonneg hp₀_le hθ0.le
    have h2 : (3 * ll) ^ θ = (3 : ℝ) ^ θ * ll ^ θ :=
      Real.mul_rpow (by norm_num) hll_pos.le
    have h3 : ll ^ (1 - θ) * ll ^ θ = ll := by
      rw [← Real.rpow_add hll_pos, sub_add_cancel, Real.rpow_one]
    have h4 : 2 * K * (3 : ℝ) ^ θ * ll ^ θ ≤ ll ^ (1 - θ) * ll ^ θ :=
      mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hll_pos.le θ)
    rw [h3] at h4
    have h5 : K * p₀ ^ θ ≤ K * ((3 : ℝ) ^ θ * ll ^ θ) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hK_pos.le
    linarith
  have hKlog : (max L 0 + C) * p₀ ^ θ ≤ ll := by
    change K * p₀ ^ θ ≤ ll
    linarith
  set n : ℕ := Nat.ceil p₀
  have hp₀_n : p₀ ≤ (2 : ℝ) ^ n * T₁ := by
    have h1 : p₀ ≤ (n : ℝ) := Nat.le_ceil p₀
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * T₁ := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    linarith
  obtain ⟨M, U, hM2, hUsub, hUpos, hUfree, hUpT, hlogM⟩ :=
    iterate_halving hθ0 hθ1 hD hstep n p S (by omega) hSsub hSpos hSfree hp₀_n hKlog
  have hCp₀ : C * p₀ ^ θ ≤ K * p₀ ^ θ :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_right L 0]) (Real.rpow_nonneg hp₀_nonneg θ)
  have hlogM_gt : Real.log (Real.log ((max M₀ 2 : ℕ) : ℝ)) < Real.log (Real.log (M : ℝ)) := by
    have hB : 2 * (Real.log (Real.log ((max M₀ 2 : ℕ) : ℝ)) + 1) ≤ ll :=
      le_trans (le_max_right _ _) hll_ge
    linarith
  have hM_ge : M₀ ≤ M := by
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    have hM₀2_pos : 0 < Real.log ((max M₀ 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < max M₀ 2 by omega))
    have h1 : Real.log ((max M₀ 2 : ℕ) : ℝ) < Real.log (M : ℝ) :=
      (Real.log_lt_log_iff hM₀2_pos hlogM_pos).mp hlogM_gt
    have h2 : ((max M₀ 2 : ℕ) : ℝ) < (M : ℝ) :=
      (Real.log_lt_log_iff (by positivity) hM_real_pos).mp h1
    have h3 : max M₀ 2 < M := by exact_mod_cast h2
    exact le_trans (le_max_left M₀ 2) h3.le
  have hUsz : (U.card : ℝ) ≤ Real.exp (-T₁) * (M : ℝ) := hM₀ M hM_ge U hUsub hUfree
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hexp_lt : Real.exp T₁ < 2 * (M : ℝ) / (U.card : ℝ) := by
    rw [lt_div_iff₀ hUposR]
    have hmul : (U.card : ℝ) * Real.exp T₁ ≤ (M : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hUsz (Real.exp_pos T₁).le
      rw [mul_assoc, mul_comm (M : ℝ) (Real.exp T₁), ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul] at h
      exact h
    linarith
  have hlog_gt : T₁ < Real.log (2 * (M : ℝ) / (U.card : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos T₁) hexp_lt
    rwa [Real.log_exp] at h
  have hle_T₁ : Real.log (2 * (M : ℝ) / (U.card : ℝ)) ≤ T₁ :=
    le_trans (le_max_right 2 _) hUpT
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R1
