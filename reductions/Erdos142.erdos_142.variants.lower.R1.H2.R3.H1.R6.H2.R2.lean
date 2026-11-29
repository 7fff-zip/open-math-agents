import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6

/-!
# Sub-Quadratic Regime Discharge, Step-Restricted Fiber `(k - 1)`-AP-Freeness, and Popular Anchor Collisions

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H2` (dyadic stretched-exponential
bound for `k`-AP-free subsets `S ⊆ Finset.Icc 1 (2 ^ m)`, `k ≥ 4`, equipped with their dyadic
difference-multiplicity bucket `(W, D)`) via three unconditional structural theorems proved in
`main` — completely distinct from length-`j` supersaturation (`R6.H2.R1`):

1. **Unconditional sub-quadratic regime discharge (`sub_quadratic_exp_bound`)**:
   Whenever `S.card ^ 2 ≤ 4 * 2 ^ m`, proves unconditionally for every `0 < ε ≤ 1` and
   `0 < c ≤ Real.log 2 / 2` that `(S.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)`,
   eliminating all densities at or below `2 * 2 ^ (-m / 2)` without any external hypothesis.
2. **Step-restricted `(k - 1)`-AP-freeness of difference fibers (`fiber_no_step_ap`)**:
   For every `k`-AP-free `S` and every positive step `d₁ > 0`, the difference fiber
   `F₁ = S.filter (fun x => x + d₁ ∈ S)` contains no `(k - 1)`-term arithmetic progression of
   common difference `d₁`, since any `a, a + d₁, ..., a + (k - 2) * d₁ ∈ F₁` extends via
   `(a + (k - 2) * d₁) + d₁ = a + (k - 1) * d₁ ∈ S` to a `k`-AP in `S`.
3. **Super-quadratic second-difference energy amplification (`super_quadratic_anchor_bound`)**:
   Combines `H1` (Cauchy-Schwarz popular anchor step `d₁ ∈ W` for joint fiber intersections
   `x + d₁ ∈ S ∧ x + d₂ ∈ S`) with the dyadic bucket bound `S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D`
   in the remaining regime `4 * 2 ^ m < S.card ^ 2` (`3 ≤ S.card`) to force
   `S.card * D ≤ 6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2

open Erdos142 Finset Real
open scoped Classical

/-- Popular anchor-difference collision theorem: for every nonempty `S` and nonempty difference
bucket `W` whose fibers `S.filter (fun x => x + d ∈ S)` each have size at least `D`, Cauchy-Schwarz
and averaging yield an anchor step `d₁ ∈ W` whose joint intersections across `d₂ ∈ W` satisfy
`W.card * D ^ 2 ≤ S.card * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card`. -/
def H1 : Prop :=
  ∀ (S W : Finset ℕ) (D : ℕ), S.Nonempty → W.Nonempty →
    (∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card) →
    ∃ d₁ ∈ W,
      W.card * D ^ 2 ≤
        S.card * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card

/-- Super-quadratic dyadic stretched-exponential bound equipped with a step-restricted `(k - 1)`-AP-free
anchor fiber `d₁ ∈ W` and high second-difference collision count across `W`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      4 * 2 ^ m < S.card ^ 2 →
      (∃ W : Finset ℕ, ∃ D d₁ : ℕ,
        W ⊆ Finset.Icc 1 (2 ^ m) ∧ 1 ≤ D ∧ D ≤ 2 ^ m ∧ d₁ ∈ W ∧
        S.card ^ 2 ≤ 6 * (m + 1) * W.card * D ∧
        D ≤ (S.filter (fun x => x + d₁ ∈ S)).card ∧
        (S.filter (fun x => x + d₁ ∈ S)).card < 2 * D ∧
        (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₁ ∈ S.filter (fun x => x + d₁ ∈ S)) ∧
        S.card * D ≤
          6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card) →
      (S.card : ℝ) ≤ C₀ * (2 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε)

/-- Unconditional sub-quadratic bound: whenever `S.card ^ 2 ≤ 4 * 2 ^ m` (`1 ≤ m`), any exponent
`0 < ε ≤ 1` and rate `0 < c ≤ Real.log 2 / 2` satisfy
`(S.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)`. -/
lemma sub_quadratic_exp_bound {m : ℕ} {S : Finset ℕ} {c ε : ℝ}
    (hm : 1 ≤ m) (_hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc_le : c ≤ Real.log 2 / 2)
    (hsub : S.card ^ 2 ≤ 4 * 2 ^ m) :
    (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrpow_le_m : (m : ℝ) ^ ε ≤ (m : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hm_ge1 hε1
    rwa [Real.rpow_one] at h1
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  have hrpow_nonneg : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg hm_nonneg ε
  have hexponent : 2 * c * (m : ℝ) ^ ε ≤ (m : ℝ) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hc_nonneg : 0 ≤ c
    · calc
        2 * c * (m : ℝ) ^ ε ≤ 2 * c * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le_m (by linarith)
        _ ≤ (Real.log 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hm_nonneg
        _ = (m : ℝ) * Real.log 2 := mul_comm _ _
    · have hc_neg : c < 0 := lt_of_not_ge hc_nonneg
      have hneg : 2 * c * (m : ℝ) ^ ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hrpow_nonneg
      exact hneg.trans (mul_nonneg hm_nonneg hlog2_pos.le)
  have hone_le_prod : (1 : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-2 * c * (m : ℝ) ^ ε) := by
    have hpow2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hpow2, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hsub_real : (S.card : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ m := by exact_mod_cast hsub
  have hsq_le :
      (S.card : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 := by
    have hrhs_eq :
        (2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ^ 2 =
          (4 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * Real.exp (-2 * c * (m : ℝ) ^ ε)) := by
      have hexp_sq :
          Real.exp (-c * (m : ℝ) ^ ε) ^ 2 = Real.exp (-2 * c * (m : ℝ) ^ ε) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        (2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) ^ 2
            = 4 * ((2 : ℝ) ^ m) ^ 2 * Real.exp (-c * (m : ℝ) ^ ε) ^ 2 := by ring
        _ = 4 * ((2 : ℝ) ^ m) ^ 2 * Real.exp (-2 * c * (m : ℝ) ^ ε) := by rw [hexp_sq]
        _ = (4 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * Real.exp (-2 * c * (m : ℝ) ^ ε)) := by ring
    rw [hrhs_eq]
    calc
      (S.card : ℝ) ^ 2 ≤ (4 * (2 : ℝ) ^ m) * 1 := by linarith
      _ ≤ (4 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * Real.exp (-2 * c * (m : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hone_le_prod (by positivity)
  have hrhs_nonneg : 0 ≤ 2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by positivity
  have hlhs_nonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- If `S` is `k`-AP-free (`3 ≤ k`) and `0 < d₁`, then the difference fiber
`S.filter (fun x => x + d₁ ∈ S)` contains no `(k - 1)`-term progression with common difference `d₁`. -/
lemma fiber_no_step_ap {k d₁ : ℕ} {S : Finset ℕ}
    (hk : 3 ≤ k) (hd₁ : 0 < d₁) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₁ ∈ S.filter (fun x => x + d₁ ∈ S) := by
  intro a hall
  let P : Finset ℕ := (Finset.range k).image (fun i => a + i * d₁)
  have hinj : Function.Injective (fun i : ℕ => a + i * d₁) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd₁ (Nat.add_left_cancel hij)
  have hP_card : P.card = k := by
    simp [P, Finset.card_image_of_injective _ hinj]
  have hP_sub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi_range, rfl⟩ := hx
    have hi : i < k := Finset.mem_range.mp hi_range
    by_cases hilt : i < k - 1
    · exact (Finset.mem_filter.mp (hall i hilt)).1
    · have hieq : i = k - 1 := by omega
      subst hieq
      have hprev := (Finset.mem_filter.mp (hall (k - 2) (by omega))).2
      have hstep_eq : a + (k - 2) * d₁ + d₁ = a + (k - 1) * d₁ := by
        have hk2 : k - 1 = (k - 2) + 1 := by omega
        rw [hk2, Nat.add_mul, one_mul, Nat.add_assoc]
      rwa [hstep_eq] at hprev
  have hP_ap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d₁, ?_, ?_⟩
    · simp [hP_card]
    · ext x
      simp [P]
  have hle := hfree (P : Set ℕ) hP_sub hP_ap
  have hk_gt1 : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 1 < k)
  exact hk_gt1.not_ge hle

/-- Super-quadratic bucket algebra: when `4 * 2 ^ m < S.card ^ 2` (`1 ≤ m`), we have `3 ≤ S.card`,
`W.Nonempty`, `S.card ^ 2 ≤ 6 * (m + 1) * W.card * D`, and an anchor `d₁ ∈ W` from `H1` also satisfies
`S.card * D ≤ 6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card`. -/
lemma super_quadratic_anchor_bound (hanchor : H1) {m D : ℕ} {S W : Finset ℕ}
    (hm : 1 ≤ m) (_hD : 1 ≤ D) (hquad : 4 * 2 ^ m < S.card ^ 2)
    (hbucket : S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D)
    (hfib_ge : ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card) :
    3 ≤ S.card ∧
    S.card ^ 2 ≤ 6 * (m + 1) * W.card * D ∧
    ∃ d₁ ∈ W,
      S.card * D ≤
        6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card := by
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
    simpa using this
  have hcard_sq_gt8 : 8 < S.card ^ 2 := by omega
  have hcard_ge3 : 3 ≤ S.card := by
    by_contra! hlt
    interval_cases S.card <;> omega
  have hsq_le_pair : 2 * S.card ^ 2 ≤ 3 * (S.card * (S.card - 1)) := by
    have h23 : 2 * S.card ≤ 3 * (S.card - 1) := by omega
    calc
      2 * S.card ^ 2 = S.card * (2 * S.card) := by ring
      _ ≤ S.card * (3 * (S.card - 1)) := Nat.mul_le_mul_left _ h23
      _ = 3 * (S.card * (S.card - 1)) := by ring
  have h2sq_le_12 : 2 * S.card ^ 2 ≤ 2 * (6 * (m + 1) * W.card * D) := by
    calc
      2 * S.card ^ 2 ≤ 3 * (S.card * (S.card - 1)) := hsq_le_pair
      _ ≤ 3 * (4 * (m + 1) * W.card * D) := Nat.mul_le_mul_left 3 hbucket
      _ = 2 * (6 * (m + 1) * W.card * D) := by ring
  have hsq_le_6 : S.card ^ 2 ≤ 6 * (m + 1) * W.card * D :=
    Nat.le_of_mul_le_mul_left h2sq_le_12 (by decide : 0 < 2)
  have hW_pos : 0 < W.card := by
    by_contra! hW0
    have hW_eq0 : W.card = 0 := by omega
    rw [hW_eq0] at hsq_le_6
    nlinarith
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hW_ne : W.Nonempty := Finset.card_pos.mp hW_pos
  obtain ⟨d₁, hd₁W, hcs⟩ := hanchor S W D hS_ne hW_ne hfib_ge
  refine ⟨hcard_ge3, hsq_le_6, d₁, hd₁W, ?_⟩
  set colSum : ℕ := ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card
  have hmul_D : S.card ^ 2 * D ≤ 6 * (m + 1) * (W.card * D ^ 2) := by
    calc
      S.card ^ 2 * D ≤ (6 * (m + 1) * W.card * D) * D := Nat.mul_le_mul_right D hsq_le_6
      _ = 6 * (m + 1) * (W.card * D ^ 2) := by ring
  have hmul_cs : S.card ^ 2 * D ≤ S.card * (6 * (m + 1) * colSum) := by
    calc
      S.card ^ 2 * D ≤ 6 * (m + 1) * (W.card * D ^ 2) := hmul_D
      _ ≤ 6 * (m + 1) * (S.card * colSum) := Nat.mul_le_mul_left (6 * (m + 1)) hcs
      _ = S.card * (6 * (m + 1) * colSum) := by ring
  have hlhs_eq : S.card * (S.card * D) = S.card ^ 2 * D := by ring
  rw [← hlhs_eq] at hmul_cs
  exact Nat.le_of_mul_le_mul_left hmul_cs (by omega : 0 < S.card)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H2 := by
  intro hanchor hsuper k hk
  obtain ⟨C₀, c₀, ε, hC₀, hc₀, hε0, hε1, hbound⟩ := hsuper k hk
  let C : ℝ := max 2 C₀
  let c : ℝ := min (Real.log 2 / 2) c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left (2 : ℝ) C₀)
  have hc_pos : 0 < c := lt_min (by positivity) hc₀
  refine ⟨C, c, ε, hC_pos, hc_pos, hε0, ?_⟩
  intro m S hm hS hfree _hcard2 _henergy _hpop hbucket_ex
  by_cases hquad : S.card ^ 2 ≤ 4 * 2 ^ m
  · -- Sub-quadratic regime discharged unconditionally
    have hsub := sub_quadratic_exp_bound hm hε0 hε1 (min_le_left (Real.log 2 / 2) c₀) hquad
    have h2_le_C : (2 : ℝ) ≤ C := le_max_left (2 : ℝ) C₀
    calc
      (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := hsub
      _ ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by gcongr
  · -- Super-quadratic regime: extract step-restricted (k-1)-AP-free anchor fiber with high collisions
    have hquad_gt : 4 * 2 ^ m < S.card ^ 2 := Nat.lt_of_not_le hquad
    obtain ⟨W, D, hW_sub, hD1, hD_le, hbucket, hfib⟩ := hbucket_ex
    obtain ⟨_hcard3, hsq6, d₁, hd₁W, hcoll⟩ :=
      super_quadratic_anchor_bound hanchor hm hD1 hquad_gt hbucket (fun d hd => (hfib d hd).1)
    have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (hW_sub hd₁W)).1
    have hno_step_ap := fiber_no_step_ap (by omega : 3 ≤ k) hd₁_pos hfree
    have hsup_S := hbound m S hm hS hfree hquad_gt
      ⟨W, D, d₁, hW_sub, hD1, hD_le, hd₁W, hsq6, (hfib d₁ hd₁W).1, (hfib d₁ hd₁W).2,
        hno_step_ap, hcoll⟩
    have hC₀_le_C : C₀ ≤ C := le_max_right (2 : ℝ) C₀
    have hc_le_c₀ : c ≤ c₀ := min_le_right (Real.log 2 / 2) c₀
    have hm_rpow_nonneg : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg m) ε
    have hexp_mono : Real.exp (-c₀ * (m : ℝ) ^ ε) ≤ Real.exp (-c * (m : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      (S.card : ℝ) ≤ C₀ * (2 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε) := hsup_S
      _ ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
        have h1 : C₀ * (2 : ℝ) ^ m ≤ C * (2 : ℝ) ^ m := by gcongr
        exact mul_le_mul h1 hexp_mono (Real.exp_pos _).le (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2
